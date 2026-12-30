"""Exercise the site commands in an isolated copy with and without community content."""

import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET


REPO = Path(__file__).resolve().parents[1]
SITE = "https://floodproofs.com"
PNG = base64.b64decode(
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mP8/x8AAwMCAO+ip1sAAAAASUVORK5CYII="
)


class SiteBuildTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix=".site-test-", dir=REPO)
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.site = self.root / "site"
        shutil.copytree(REPO / "site", self.site, ignore=shutil.ignore_patterns("dist"))
        (self.root / "registry").mkdir()
        shutil.copy2(REPO / "registry" / "campaign_ledger.json", self.root / "registry" / "campaign_ledger.json")
        shutil.copytree(REPO / ".agents" / "skills", self.root / ".agents" / "skills")
        (self.root / "ideas").mkdir()
        shutil.copy2(REPO / "ideas" / "backlog.example.jsonl", self.root / "ideas" / "backlog.example.jsonl")
        shutil.copy2(
            REPO / "ideas" / "reassessment_register.example.json",
            self.root / "ideas" / "reassessment_register.example.json",
        )
        for comp in (REPO / "domains").glob("*/comparator.json"):
            dst = self.root / "domains" / comp.parent.name
            dst.mkdir(parents=True, exist_ok=True)
            shutil.copy2(comp, dst / "comparator.json")
            tc = comp.with_name("lean-toolchain")
            if tc.is_file():
                shutil.copy2(tc, dst / "lean-toolchain")
        self.dist = self.site / "dist"
        self.preprints = self.root / "preprints"

    def run_python(self, *args, expected=0):
        result = subprocess.run(
            [sys.executable, "-I", "-B", *map(str, args)], cwd=self.root,
            env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
            capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=30,
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result.stdout + result.stderr

    def build_and_verify(self, *args):
        self.run_python(self.site / "build_site.py", *args)
        result = self.run_python(self.site / "verify_site.py")
        self.assertIn("0 failure(s)", result)
        result = self.run_python(REPO / "scripts" / "leak_scan.py", "--root", self.dist)
        self.assertIn("0 hit(s)", result)
        return json.loads(self.read("feeds/hub.json"))

    def read(self, name):
        return (self.dist / name).read_text(encoding="utf-8")

    def put(self, name, content):
        path = self.preprints / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(content) if isinstance(content, dict) else content, encoding="utf-8")

    def test_offline_build_verifies_and_matches_frozen_domain_records(self):
        feed = self.build_and_verify()
        packs = {
            p.parent.name: len(json.loads(p.with_name("comparator.json").read_text(encoding="utf-8"))["theorem_names"])
            for p in (REPO / "domains").glob("*/lakefile.toml")
        }
        self.assertEqual({p["path"].split("/")[1]: p["theorems"] for p in feed["domain_packs"]}, packs)
        self.assertEqual(len(packs), 28)
        receipts = feed["tier_a_main"]["receipts"]
        self.assertEqual(set(receipts), {"domains/swmm", "domains/benchmark1d2d", "domains/faer_direct_accel",
                                        "domains/ep45_flow_roughness", "domains/subgrid_htab_bias",
                                        "domains/fenchel_zero_solve_cert",
                                        "domains/subgrid_fwave_conservation",
                                        "domains/prox_cheb_kron_conservation",
                                        "domains/subgrid_tilted_weir_impossibility",
                                        "domains/lts_drd_conservation",
                                        "domains/kron_lts_nepin_guarantees",
                                        "domains/cheb_eft_delestre_barriers", "domains/mass_conservation_krylov"})
        for domain, receipt in receipts.items():
            with self.subTest(domain=domain):
                path = REPO / "registry" / "certificates" / receipt["certificate"].rsplit("/", 1)[1]
                raw = path.read_bytes().replace(b"\r\n", b"\n")
                data = json.loads(raw)
                self.assertEqual(data["domain"], domain)
                self.assertEqual(receipt["sha256"], hashlib.sha256(raw).hexdigest())
                self.assertTrue(receipt["actions_run"].endswith("/" + str(data["job_id"])))
        self.assertEqual([p.name for p in (self.dist / "papers").glob("*.html")], ["floodproofs-flagship.html"])
        disk_skills = sorted(p.name for p in (REPO / ".agents" / "skills").iterdir() if p.is_dir())
        self.assertEqual(sorted(feed["knowledge_factory"]["skills"]), disk_skills)
        self.assertEqual(feed["knowledge_factory"]["skill_count"], len(disk_skills))
        self.assertIn('id="pillars"', self.read("index.html"))
        self.assertIn('class="brand-mark"', self.read("index.html"))
        for svg_name in ("favicon.svg", "logo.svg", "logo-light.svg", "logo-dark.svg"):
            self.assertTrue((self.dist / svg_name).is_file(), svg_name)
        for png_name in (
            "logo.png", "logo-light.png", "logo-dark.png",
            "logo-mark-day.png", "logo-mark-night.png",
            "logo-card-day.png", "logo-card-night.png",
        ):
            png_bytes = (self.dist / png_name).read_bytes()
            self.assertTrue(png_bytes.startswith(b"\x89PNG\r\n\x1a\n"), png_name)
        for lockup in ("logo-light.svg", "logo-dark.svg"):
            svg_txt = self.read(lockup)
            self.assertIn("OPEN FLOOD SCIENCE", svg_txt)
            self.assertIn("LLM FORWARD", svg_txt)
            self.assertNotIn("LEAN 4", svg_txt)
        self.assertIn('id="factory"', self.read("factory.html"))
        self.assertIn('id="skills-search"', self.read("factory.html"))
        self.assertIn("inside-the-floodproofs-knowledge-factory", self.read("articles.html"))
        self.assertTrue((self.dist / "articles" / "inside-the-floodproofs-knowledge-factory.html").is_file())
        self.assertFalse((self.dist / "domains.html").exists())
        self.assertFalse((self.dist / "methodology.html").exists())
        self.assertFalse((self.dist / "publications.html").exists())
        self.assertTrue((self.dist / "preprints.html").is_file())
        proofs_json = json.loads(self.read("proofs.json"))
        self.assertEqual(proofs_json["schema"], "floodproofs-proofs/1")
        # When this fails because a pack or a statement was added, the date is out of date as well: set AS_OF
        # and AS_OF_INVENTORY in site/build_site.py, then this line.
        self.assertEqual(
            (proofs_json["generated"], proofs_json["summary"]["core_packs"], proofs_json["summary"]["core_frozen_theorems"]),
            ("2026-12-28", 28, 531),
        )
        self.assertEqual(sum(len(p["theorems"]) for p in proofs_json["core_packs"]), 531)
        subgrid = next(p for p in proofs_json["core_packs"] if p["id"] == "subgrid_fwave_conservation")
        self.assertEqual(len(subgrid["theorems"]), 6)
        self.assertEqual(subgrid["trust_tier"], "tier_a_slsa")
        self.assertTrue(subgrid["receipt"]["certificate"].endswith("/20261226T235959Z-9fd6b39c.json"))
        pressure = next(p for p in proofs_json["core_packs"] if p["id"] == "prox_cheb_kron_conservation")
        self.assertEqual(len(pressure["theorems"]), 6)
        self.assertEqual(pressure["trust_tier"], "tier_a_slsa")
        self.assertTrue(pressure["receipt"]["certificate"].endswith("/20261227T000711Z-2a79a637.json"))
        waves = next(p for p in proofs_json["core_packs"] if p["id"] == "subgrid_tilted_weir_impossibility")
        self.assertEqual(len(waves["theorems"]), 5)
        self.assertEqual(waves["trust_tier"], "tier_a_slsa")
        self.assertTrue(waves["receipt"]["certificate"].endswith("/20261227T001341Z-86835b5e.json"))
        lts = next(p for p in proofs_json["core_packs"] if p["id"] == "lts_drd_conservation")
        self.assertEqual(len(lts["theorems"]), 6)
        self.assertEqual(lts["trust_tier"], "tier_a_slsa")
        self.assertTrue(lts["receipt"]["certificate"].endswith("/20261227T001946Z-ce47fc32.json"))
        kron = next(p for p in proofs_json["core_packs"] if p["id"] == "kron_lts_nepin_guarantees")
        self.assertEqual(len(kron["theorems"]), 6)
        self.assertEqual(kron["trust_tier"], "tier_a_slsa")
        self.assertTrue(kron["receipt"]["certificate"].endswith("/20261227T005310Z-57f35fcb.json"))
        barriers = next(p for p in proofs_json["core_packs"] if p["id"] == "cheb_eft_delestre_barriers")
        self.assertEqual(len(barriers["theorems"]), 5)
        self.assertEqual(barriers["trust_tier"], "tier_a_slsa")
        self.assertTrue(barriers["receipt"]["certificate"].endswith("/20261227T010319Z-d2f82ce1.json"))
        mass = next(p for p in proofs_json["core_packs"] if p["id"] == "mass_conservation_krylov")
        self.assertEqual(len(mass["theorems"]), 15)
        self.assertEqual(mass["trust_tier"], "tier_a_slsa")
        self.assertTrue(mass["receipt"]["certificate"].endswith("/20261228T133353Z-59d16899.json"))
        self.assertEqual(proofs_json["summary"]["community_proof_submissions"], 0)
        factory_json = json.loads(self.read("factory.json"))
        self.assertEqual(factory_json["schema"], "floodproofs-factory/1")
        self.assertEqual(factory_json["summary"]["skill_count"], len(disk_skills))
        self.assertEqual(sorted(s["slug"] for s in factory_json["skills"]), disk_skills)
        self.assertEqual(len(factory_json["controls"]), 8)
        self.assertEqual(len(factory_json["referee_lanes"]), 7)
        self.assertEqual(len(factory_json["example_backlog"]["items"]), 4)
        self.assertEqual(factory_json["summary"]["spiral_phases"], 6)
        self.assertEqual(factory_json["summary"]["example_reassessment_entries"], 3)
        self.assertEqual(len(factory_json["discovery_spiral"]["phases"]), 6)
        self.assertEqual(
            factory_json["reassessment_register"]["schema"],
            "floodproofs-reassessment-register/1",
        )
        self.assertIn("/domains /proofs 301", self.read("_redirects"))
        self.assertIn("/methodology /factory 301", self.read("_redirects"))
        self.assertIn("/publications /preprints 301", self.read("_redirects"))

    def test_new_statements_cannot_appear_under_the_old_date(self):
        builder = self.site / "build_site.py"
        text = builder.read_text(encoding="utf-8")
        self.assertIn("AS_OF_INVENTORY = (28, 531)", text)
        builder.write_text(text.replace("AS_OF_INVENTORY = (28, 531)", "AS_OF_INVENTORY = (28, 530)"), encoding="utf-8")
        self.assertIn("Set AS_OF and AS_OF_INVENTORY together", self.run_python(builder, expected=1))

    def test_rust_packs_are_not_presented_as_reviewed_attested_or_about_compiled_code(self):
        self.build_and_verify()
        packs = {p["id"]: p for p in json.loads(self.read("proofs.json"))["core_packs"]}
        for name in ("h5_limits_l1code", "calendar_hinnant_l1code", "terrio_codec_l1code"):
            with self.subTest(pack=name):
                self.assertEqual(packs[name]["trust_tier"], "local_hypothesis")
                self.assertIsNone(packs[name]["receipt"])
                self.assertIn("HYPOTHESIS", packs[name]["verification_label"])
        # Each of these sentences was once published, or stands for one that was. verify_site.py must refuse it.
        article = self.site / "src" / "articles" / "extracting-rust-hydraulics-into-lean4.md"
        text = article.read_text(encoding="utf-8")
        for claim in (
            "An L1-code proof verifies the actual Rust functions your users compile and run.",
            "They have passed clean local Lean `v4.36.0` replay and cross-family review.",
            "Twenty-one isolated Lean 4 packages now live on `main`.",
            "There are 21 Lean 4 packages on `main`.",
        ):
            with self.subTest(claim=claim):
                article.write_text(text + "\n" + claim + "\n", encoding="utf-8")
                self.run_python(self.site / "build_site.py")
                result = self.run_python(self.site / "verify_site.py", expected=1)
                self.assertIn("FAIL extracting-rust-hydraulics-into-lean4.html" if "Twenty" in claim
                              else "FAIL articles/extracting-rust-hydraulics-into-lean4.html", result)

    def test_factory_iterative_discovery_spiral_and_reassessment_register(self):
        import importlib.util

        self.build_and_verify()
        kf_html = self.read("factory.html")
        for token in (
            'id="spiral"',
            'id="reassessment-register"',
            'id="fp-spiral-t"',
            'id="fp-spiral-d"',
            "Discovery Is Never Done",
            "Discovery is never done; it is only paused to formalize findings",
            "Frontier Brainstorming &amp; Literature Mining",
            "Fast Empirical Kill-Testing &amp; Profiling",
            "Mechanism Extraction from Both Wins AND Failures",
            "Formalization Checkpoint (Pause Discovery)",
            "Trigger-Driven Re-Assessment Pass",
            "Frontier Expansion &amp; Open Knowledge Sharing",
            "floodproofs-reassessment-register/1",
            "REASSESS-0001",
            "REASSESS-0002",
            "REASSESS-0003",
            "finalized_kill",
            "reopened",
            "promoted",
            "reopen_triggers",
            "evidence_checkpoint",
        ):
            self.assertIn(token, kf_html)

        # Inline spiral SVG is valid standalone XML, strict-CSP clean, and carries explicit fallback attributes
        svg_matches = re.findall(r'<svg\b[^>]*aria-labelledby="fp-spiral-t fp-spiral-d".*?</svg>', kf_html, re.S)
        self.assertEqual(len(svg_matches), 1)
        spiral_svg = svg_matches[0]
        for fallback_attr in ('fill="#F6F4EE"', 'stroke="#1D3A5F"', 'stroke="#1E6B3A"', 'stroke="#B5651D"', 'font-family='):
            self.assertIn(fallback_attr, spiral_svg)
        spec = importlib.util.spec_from_file_location("vs_spiral_svg", self.site / "verify_site.py")
        vs_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(vs_mod)
        self.assertEqual(vs_mod._svg_csp_problems(spiral_svg), [])

        # factory.json exposes the 6-phase spiral, register schema, worked entries, and re-assessment prompt
        factory_json = json.loads(self.read("factory.json"))
        spiral = factory_json["discovery_spiral"]
        self.assertIn("Discovery is never done", spiral["doctrine"])
        self.assertEqual([p["number"] for p in spiral["phases"]], ["01", "02", "03", "04", "05", "06"])
        self.assertTrue(spiral["spec_url"].endswith("/docs/ITERATIVE_DISCOVERY_SPIRAL.md"))
        reg = factory_json["reassessment_register"]
        self.assertEqual(reg["schema"], "floodproofs-reassessment-register/1")
        self.assertEqual(reg["verdicts"], ["finalized_kill", "reopened", "promoted"])
        self.assertTrue(
            {"reopen_triggers", "mechanism", "verdict", "evidence_checkpoint"} <= set(reg["required_fields"])
        )
        self.assertEqual(len(reg["entries"]), 3)
        self.assertEqual({e["verdict"] for e in reg["entries"]}, {"finalized_kill", "reopened", "promoted"})
        self.assertTrue(factory_json["prompts"].get("reassessment_pass"))

        # Fail-closed: an invalid verdict or missing register file stops build_site.py cleanly
        reg_path = self.root / "ideas" / "reassessment_register.example.json"
        bad_data = json.loads(reg_path.read_text(encoding="utf-8"))
        bad_data["entries"][0]["verdict"] = "maybe_later"
        reg_path.write_text(json.dumps(bad_data), encoding="utf-8")
        out_bad = self.run_python(self.site / "build_site.py", expected=1)
        self.assertIn("invalid verdict", out_bad)
        reg_path.unlink()
        out_missing = self.run_python(self.site / "build_site.py", expected=1)
        self.assertIn("Missing worked re-assessment register template", out_missing)

    def test_community_preprint_and_software_are_safe_and_listed(self):
        slug = "rainfall-note"
        software = "rainfall-tools"
        withdrawn = "withdrawn-note"
        attack = "<script>alert(1)</script>"
        self.put("publishing/publications.json", {"publications": [
            {"slug": "floodproofs-flagship", "title": "Never replace the built-in flagship"},
            {"slug": "unavailable"},
            {"slug": slug, "type": "preprint", "title": "Runoff <Study> __NAV__",
             "source_repo": "example/rainfall", "source_pr": 7, "posted": "2026-12-11",
             "review_label": "posted", "lean_label": "lean-compiles"},
            {"slug": software, "type": "software", "lean_label": "no-lean"},
            {"slug": withdrawn, "status": "withdrawn", "status_reason": "Withdrawn by author."},
            {"slug": "held-draft", "type": "preprint"},
            {"slug": "indexed-draft", "type": "preprint", "status": "draft"},
        ]})
        self.put(f"papers/{slug}/metadata.json", {
            "credit": "named", "authors": [{"name": "R. Flood & Co.", "orcid": "0009-0009-3288-8204"}],
            "does_not_show": "No forecast skill " + attack, "abstract": "A bounded runoff example.",
            "ai_assistance": {"used": True, "statement": "AI assisted with editing " + attack},
        })
        self.put(f"papers/{slug}/manuscript.md", "\n".join((
            "# Runoff", "## Methods", "", "**Rainfall** inflows and " + attack,
            '<style>body { display: none }</style><img src=x onerror="alert(2)">',
            "[unsafe](javascript:alert(1)) [also unsafe](data:text/html,evil) [bad](//example.org)",
            "[wrong origin](https://floodproofs.com/missing) [missing](missing.md)",
            "[source](https://example.org/source) ![Rainfall](figures/rain.png)",
            "![disallowed](figures/disguised.jpg) ![remote](https://example.org/remote.png)",
        )))
        figures = self.preprints / "papers" / slug / "figures"
        figures.mkdir()
        (figures / "rain.png").write_bytes(PNG)
        (figures / "disguised.jpg").write_bytes(b"<svg/>")
        self.put(f"papers/{slug}/references.bib", "@misc{rain, title={" + attack + "}}")
        self.put(f"papers/{slug}/screening/one.json", {
            "model_family": "Family One", "decision": "POST",
            "findings": [{"severity": "SUGGESTION", "problem": "Clarify range " + attack}],
        })
        self.put(f"papers/{slug}/screening/two.json", {
            "model_family": "Family Two", "decision": "POST", "findings": [],
        })
        self.put(f"papers/{software}/metadata.json", {
            "title": "Rainfall Tools", "credit": "handle", "credit_name": "@rain-tools",
            "authors": [{"name": "Private byline"}],
            "ai_assistance": {"used": None, "statement": None},
            "software": {"repository_url": "https://github.com/example/tools",
                         "experimental_or_regulatory_scope": "Experimental runoff model.",
                         "llm_assistance": {"statement": "AI helped with Rust tests."}},
        })
        self.put(f"papers/{withdrawn}/metadata.json", {"title": "Withdrawn note", "abstract": "Removed abstract"})
        self.put(f"papers/{withdrawn}/manuscript.md", "Removed manuscript")
        self.put("papers/held-draft/metadata.json", {"hold": ["attribution"]})
        self.put("papers/unlisted/metadata.json", {"title": "Unlisted draft"})
        self.put("papers/indexed-draft/metadata.json", {"title": "Indexed draft"})

        feed = self.build_and_verify("--preprints-dir", self.preprints)
        text = self.read(f"papers/{slug}.html")
        for token in (
            "Runoff &lt;Study&gt; __NAV__", "R. Flood &amp; Co.", "href=\"https://orcid.org/0009-0009-3288-8204\"",
            "preprint</span>", "lean-compiles</span>", "What This Does NOT Show",
            "AI-assistance disclosure", "https://github.com/example/rainfall/pull/7", "BibTeX",
            "<details><summary>Review Panel Screening</summary>", "Family One · POST", "Family Two · POST",
            "&lt;script&gt;alert(1)&lt;/script&gt;", "<strong>Rainfall</strong>",
            f'<img src="{slug}/figures/rain.png"', "&lt;style&gt;",
        ):
            self.assertIn(token, text)
        for token in ("<script>", "<style>", "href=\"javascript:", "href=\"data:", 'href="//',
                      'href="missing.md"', 'src="https:', '<img src=x'):
            self.assertNotIn(token, text)
        self.assertEqual((self.dist / f"papers/{slug}/figures/rain.png").read_bytes(), PNG)
        self.assertIn('&lt;img src=x onerror=&quot;alert(2)&quot;&gt;', text)
        self.assertFalse((self.dist / f"papers/{slug}/figures/disguised.jpg").exists())
        self.assertIn("default-src 'none'; script-src 'self'", self.read("_headers"))
        self.assertNotIn("unsafe-inline", self.read("_headers"))
        software_page = self.read(f"papers/{software}.html")
        for token in ("software</span>", "@rain-tools", "https://github.com/example/tools",
                      "AI helped with Rust tests.", "Experimental runoff model.", "@misc{rainfall-tools"):
            self.assertIn(token, software_page)
        self.assertNotIn("Private byline", software_page)
        self.assertIn("Withdrawn by author.", self.read(f"papers/{withdrawn}.html"))
        self.assertNotIn("Removed manuscript", self.read(f"papers/{withdrawn}.html"))
        self.assertNotIn("Removed abstract", self.read("feeds/hub.json"))
        urls = {node.text for node in ET.fromstring(self.read("sitemap.xml")).iterfind(".//{*}loc")}
        feed_urls = {item["url"] for item in feed["items"]}
        for name in (slug, software, withdrawn):
            path = f"papers/{name}.html"
            url = f"{SITE}/{path}"
            self.assertIn(url, urls & feed_urls)
            self.assertIn(url, self.read("llms.txt"))
            for page in ("index.html", "preprints.html"):
                self.assertIn(f'href="{path}"', self.read(page))
        for name in ("held-draft", "indexed-draft", "unavailable", "unlisted"):
            self.assertFalse((self.dist / f"papers/{name}.html").exists())
        self.assertNotIn("Never replace the built-in flagship", self.read("index.html"))
        self.build_and_verify()
        self.assertFalse((self.dist / f"papers/{slug}.html").exists())

    def test_traversal_slug_is_rejected(self):
        self.put("publishing/publications.json", {"publications": [{"slug": "../escape"}]})
        output = self.run_python(self.site / "build_site.py", "--preprints-dir", self.preprints, expected=1)
        self.assertIn("Invalid or duplicate publication slug", output)

    def test_audit53_hardening_regressions(self):
        # Reserved slug 'index' is rejected so papers/index.html cannot hijack /papers/
        self.put("publishing/publications.json", {"publications": [{"slug": "index"}]})
        output = self.run_python(self.site / "build_site.py", "--preprints-dir", self.preprints, expected=1)
        self.assertIn("Reserved publication slug", output)

        # Benign community speed ratio (0.85-1.15x), colliding headings, __ASOF__ literal,
        # and explicit JSON null authors/findings all build and pass verify_site.py cleanly
        slug = "bench-ratio"
        self.put("publishing/publications.json", {"publications": [{
            "slug": slug, "type": "preprint", "status": "published",
            "title": "Benchmark __ASOF__ ratio check",
            "lean_label": "No Lean yet", "review_label": "Posted",
            "source_repo": "gpt-cmdr/floodproofs-preprints",
        }]})
        self.put(f"papers/{slug}/metadata.json", {
            "slug": slug, "type": "preprint",
            "title": "Benchmark __ASOF__ ratio check",
            "abstract": "Observed wall-time ratio 0.85\u20131.15\u00d7 vs baseline.",
            "credit": "named", "authors": None,
            "does_not_show": "No general claim.",
        })
        self.put(f"papers/{slug}/manuscript.md",
                 "# Title\n\nAuthor affiliation: CLB Engineering Corporation (https://clbengineering.com/llm-forward).\n\n"
                 "## Licences\n\n- **OpenSWMM Engine** (Apache-2.0; OpenSWMM Engine, Copyright 2026 HydroCouple Developers).\n\n"
                 "## Results\n\nRatio 0.85\u20131.15\u00d7.\n\n## Results-1\n\nSecond.\n\n## Results\n\nThird.\n")
        self.put(f"papers/{slug}/screening/r1-test.json", {
            "model_family": "google-gemini", "decision": "POST", "findings": None,
        })
        self.build_and_verify("--preprints-dir", self.preprints)
        paper_html = self.read(f"papers/{slug}.html")
        self.assertIn("CLB Engineering Corporation", paper_html)
        self.assertIn("OpenSWMM Engine, Copyright 2026 HydroCouple Developers", paper_html)
        self.assertNotIn("CLB Engineering", paper_html.rsplit("<footer", 1)[-1])
        index_html = self.read("index.html")
        self.assertIn("Benchmark __ASOF__ ratio check", index_html)
        self.assertRegex(index_html, r'href="/style\.css\?v=[0-9a-f]{10}"')
        self.assertRegex(index_html, r'src="/site\.js\?v=[0-9a-f]{10}"')
        self.assertNotIn("<style>", self.read("favicon.svg"))
        self.assertIn("Rendered directly from the public registry file", self.read("ledger.html"))
        ledger_rows = self.read("ledger.html").split('id="denominators"')[1].split('id="sprint"')[0].split("<tr>")
        dogfood_rows = [r for r in ledger_rows if "<code>floodproofs-self-dogfood-2026-12-10</code>" in r]
        self.assertEqual(len(dogfood_rows), 1)
        self.assertIn(">completed</span>", dogfood_rows[0])

    def test_headless_pdf_uses_as_uri_and_linux_sandbox_fallback(self):
        src = (REPO / "site" / "build_site.py").read_text(encoding="utf-8")
        self.assertIn("Path(staged_path).resolve().as_uri()", src)
        self.assertIn('"--no-sandbox"', src)
        self.assertIn('"--disable-dev-shm-usage"', src)

    def test_editorial_articles_build_rss_draft_exclusion_and_email_submit(self):
        # Drop one published test article and one draft article into temp site/src/articles
        art_dir = self.site / "src" / "articles"
        (art_dir / "custom-field-note.md").write_text(
            "---\n"
            "slug: custom-field-note\n"
            "title: Custom Field Note Test\n"
            "category: field\n"
            "date: 2026-12-11\n"
            "read_minutes: 3\n"
            "summary: Testing isolated editorial article rendering.\n"
            "anchored: proofs.html | Proofs | Ten Lean packs | ok\n"
            "---\n\n"
            "Body paragraph with `inline_code` and a [ledger link](../ledger.html).\n",
            encoding="utf-8",
        )
        (art_dir / "hidden-draft.md").write_text(
            "---\n"
            "slug: hidden-draft\n"
            "title: Should Never Publish\n"
            "category: editorial\n"
            "date: 2026-12-11\n"
            "status: draft\n"
            "read_minutes: 2\n"
            "summary: Draft article must be skipped.\n"
            "---\n\nDraft text.\n",
            encoding="utf-8",
        )
        self.build_and_verify()

        # Published article renders, appears on /articles, RSS, hub.json editorial_articles (NOT items), and sitemap
        self.assertTrue((self.dist / "articles" / "custom-field-note.html").is_file())
        self.assertFalse((self.dist / "articles" / "hidden-draft.html").exists())
        self.assertNotIn("Should Never Publish", self.read("articles.html"))
        self.assertIn("Custom Field Note Test", self.read("articles.html"))
        self.assertIn("Custom Field Note Test", self.read("feeds/articles.xml"))
        self.assertIn("Articles &amp; Field Notes", self.read("index.html"))
        self.assertIn("submit.html#article", self.read("index.html"))
        self.assertIn("By FloodProofs.com", self.read("articles/custom-field-note.html"))
        self.assertNotIn("CLB Engineering", self.read("articles/custom-field-note.html"))
        self.assertIn("submit@floodproofs.com", self.read("submit.html"))

        feed = json.loads(self.read("feeds/hub.json"))
        ed_slugs = {a["slug"] for a in feed["editorial_articles"]}
        self.assertIn("custom-field-note", ed_slugs)
        self.assertNotIn("hidden-draft", ed_slugs)
        self.assertTrue(all(a["editorial"] is True and a["not_a_theorem"] is True for a in feed["editorial_articles"]))
        self.assertNotIn("custom-field-note", [i["id"] for i in feed["items"]])
        self.assertEqual(feed["submissions"]["email_alternative"], "submit@floodproofs.com")

        # Reserved slug is rejected
        (art_dir / "bad-slug.md").write_text(
            "---\nslug: index\ntitle: Bad\ncategory: editorial\ndate: 2026-12-11\nread_minutes: 1\nsummary: Bad.\n---\n\nHi.\n",
            encoding="utf-8",
        )
        out_bad = self.run_python(self.site / "build_site.py", expected=1)
        self.assertIn("Reserved article slug", out_bad)
        (art_dir / "bad-slug.md").unlink()

        # Calendar-invalid date is rejected cleanly at load time (Audit 55 M1)
        (art_dir / "bad-date.md").write_text(
            "---\nslug: bad-date\ntitle: Bad Date\ncategory: editorial\ndate: 2026-13-45\nread_minutes: 1\nsummary: Bad.\n---\n\nHi.\n",
            encoding="utf-8",
        )
        out_date = self.run_python(self.site / "build_site.py", expected=1)
        self.assertIn("Calendar-invalid date", out_date)

    def test_community_lean_proof_appears_in_proofs_page_and_json(self):
        slug = "hand-order-proof"
        disputed = "disputed-proof"
        attack = "<script>alert(9)</script>"
        self.put("publishing/publications.json", {"publications": [
            {
                "id": "FL-2026-0099", "slug": slug, "type": "lean-proof", "status": "current",
                "title": "Order Independence " + attack,
                "posted": "2026-12-12", "review_label": "Posted", "lean_label": "Lean compiles",
                "source_repo": "gpt-cmdr/floodproofs-preprints", "source_pr": 99,
            },
            {
                "id": "FL-2026-0100", "slug": disputed, "type": "preprint", "status": "under-question",
                "status_reason": "Boundary assumption challenged in issue #12.",
                "title": "Disputed Flow Proof",
                "posted": "2026-12-12", "review_label": "Posted", "lean_label": "Lean compiles",
                "source_repo": "gpt-cmdr/floodproofs-preprints", "source_pr": 100,
            },
        ]})
        self.put(f"papers/{slug}/metadata.json", {
            "credit": "named", "authors": [{"name": "Test Author"}],
            "does_not_show": ["not-a-string-should-fallback"],
            "software": {"experimental_or_regulatory_scope": "Abstract model only " + attack},
            "abstract": "Proves order independence for a one-pass traversal model.",
        })
        self.put(f"papers/{slug}/lean/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.put(f"papers/{slug}/lean/lakefile.lean", "theorem never_compiled : False := by sorry\n")
        self.put(f"papers/{slug}/lean/.lake/cached.lean", "theorem cached_ignored : True := trivial\n")
        self.put(
            f"papers/{slug}/lean/Order.lean",
            "/- theorem fake_in_comment : True := trivial -/\n"
            "-- lemma fake_in_line : True := trivial\n"
            'def ch := \'"\'\n'
            'def raw := r#"trailing\\"#\n'
            'def note := "theorem fake_in_string : True"\n'
            + ("-- blank comment line\n" * 30000)
            + "theorem foo₁ : True := trivial\n"
            "theorem foo₂ : True := trivial\n"
            "public theorem manning_η_pos : True := trivial\n"
            "theorem id_map.{u} : True := trivial\n"
            "theorem «quoted name» : True := trivial\n"
            "set_option autoImplicit false in theorem opt_thm : True := trivial\n"
            "private lemma helper_step : True := trivial\n",
        )
        self.put(f"papers/{disputed}/metadata.json", {
            "credit": "anonymous", "does_not_show": "Single channel only.",
        })
        self.put(f"papers/{disputed}/lean/Flow.lean", "theorem disputed_thm : True := trivial\n")
        self.build_and_verify("--preprints-dir", self.preprints)
        proofs_html = self.read("proofs.html")
        self.assertIn("Order Independence &lt;script&gt;alert(9)&lt;/script&gt;", proofs_html)
        self.assertNotIn(attack, proofs_html)
        self.assertIn(f"papers/{slug}.html", proofs_html)
        self.assertIn("Under question", proofs_html)
        self.assertIn("Boundary assumption challenged in issue #12.", proofs_html)
        proofs_json = json.loads(self.read("proofs.json"))
        self.assertEqual(proofs_json["summary"]["community_proof_submissions"], 2)
        by_slug = {cp["slug"]: cp for cp in proofs_json["community_proofs"]}
        cp = by_slug[slug]
        self.assertEqual(cp["trust_tier"], "sandbox_compiled")
        self.assertEqual(cp["theorems_source"], "source_scan")
        self.assertEqual(
            cp["theorems"],
            ["foo₁", "foo₂", "manning_η_pos", "id_map", "«quoted name»", "opt_thm", "helper_step"],
        )
        self.assertEqual(cp["theorem_count"], 7)
        self.assertEqual(cp["lean_files"], ["lean/Order.lean"])
        self.assertEqual(cp["does_not_prove"], ["Abstract model only " + attack])
        dp = by_slug[disputed]
        self.assertEqual(dp["status"], "under-question")
        self.assertEqual(dp["trust_tier"], "under_question")
        self.assertEqual(dp["status_reason"], "Boundary assumption challenged in issue #12.")
        # Community research items appear immediately after flagship monograph, ahead of platform overview cards
        hub_ids = [i["id"] for i in json.loads(self.read("feeds/hub.json"))["items"]]
        self.assertEqual(hub_ids[0], "paper8-floodproofs-flagship")
        self.assertIn("community-" + slug, hub_ids[1:3])
        self.assertLess(hub_ids.index("community-" + slug), hub_ids.index("proof-registry-overview"))
        self.assertNotIn("faer Sprint 1", self.read("index.html"))

        # Missing core comparator.json must fail closed (Audit 64 m1)
        (self.root / "domains" / "hechms" / "comparator.json").unlink()
        out_missing = self.run_python(self.site / "build_site.py", expected=1)
        self.assertIn("Missing frozen comparator manifest", out_missing)

    def test_credit_model_vintage_versions_responses_and_replies(self):
        orig = "weir-study"
        followup = "weir-replication"
        c1 = "a" * 40
        c2 = "b" * 40
        attack = "<script>alert(7)</script>"
        self.put("publishing/publications.json", {"publications": [
            {
                "id": "FL-2026-0101", "slug": orig, "version": "v2", "type": "preprint",
                "title": "Weir Discharge Study", "source_repo": "gpt-cmdr/floodproofs-preprints",
                "source_pr": 41, "source_commit": c2, "posted": "2026-12-13",
                "review_label": "posted", "lean_label": "No Lean", "status": "current",
                "versions": [
                    {"version": "v1", "posted": "2026-12-10", "source_pr": 39,
                     "source_commit": c1, "notes": "Initial posting."},
                ],
            },
            {
                "id": "FL-2026-0102", "slug": followup, "version": "v1", "type": "evidence",
                "title": "Independent Weir Replication", "source_repo": "gpt-cmdr/floodproofs-preprints",
                "source_pr": 42, "source_commit": c2, "posted": "2026-12-13",
                "review_label": "posted", "lean_label": "No Lean", "status": "current",
            },
        ]})
        self.put(f"papers/{orig}/metadata.json", {
            "version": "v2",
            "version_notes": "Clarified submergence limit and added benchmark table.",
            "credit": "named",
            "authors": [{"name": "Jane Engineer"}],
            "contributors": [{"name": "Upstream Helper " + attack, "github": "helper",
                              "contribution": "Reported edge case", "url": "https://github.com/example/repo/issues/5"}],
            "curated_by": "Jane Engineer",
            "human_verification": "human-directed-agent-verified",
            "does_not_show": "Submerged tailwater conditions.",
            "ai_assistance": {"used": True, "builder_families": ["anthropic-claude"],
                              "builder_models": ["claude-sonnet-5-5"],
                              "statement": "Drafted with Claude; checked against tests."},
        })
        self.put(f"papers/{orig}/manuscript.md", "# Weir Discharge Study\n\nDry-tailwater test.\n")
        self.put(f"papers/{orig}/screening/v2-1-openai-gpt.json", {
            "schema": "floodlean-screening/1", "commit": c2, "model_family": "openai-gpt",
            "model_id": "gpt-6.2-sol", "screened_at": "2026-12-13", "submission_version": "v2",
            "review_kind": "version-update", "decision": "POST", "on_topic": True,
            "claims": [], "findings": [], "lean_in_words": [], "does_not_show": "Submerged flow.", "not_checked": [],
        })
        self.put(f"papers/{orig}/screening/1-anthropic-claude.json", {
            "schema": "floodlean-screening/1", "commit": c1, "model_family": "anthropic-claude",
            "decision": "POST", "on_topic": True,
            "claims": [], "findings": [], "lean_in_words": [], "does_not_show": "Submerged flow.", "not_checked": [],
        })
        self.put(f"papers/{orig}/replies/maintainer-reply.md",
                 "# Maintainer Note\n\nConfirmed in release 2.1 " + attack + "\n\n```bash\n# install first\n## then run\n```\n\n##\n\nPreserved paragraph.\n")
        self.put(f"papers/{followup}/metadata.json", {
            "version": "v1", "credit": "handle", "credit_name": "hydro-bot",
            "human_verification": "agent-generated-unreviewed",
            "responds_to": [
                {"id": "FL-2026-0101", "version": "v2", "relation": "replicates", "note": "Matches within 1e-12."},
                {"id": "FL-2026-0001", "version": "v1", "relation": "extends", "note": "Tests flagship workflow."},
            ],
            "does_not_show": "Manual human audit.",
        })
        self.put(f"papers/{followup}/manuscript.md", "# Independent Weir Replication\n\nMatched.\n")

        # Audit 74 edge-case fixtures: non-string human_verification (M2), withdrawn hygiene (m2),
        # hostile versions[] filtering (m3), anonymous+curated_by guard (m1), software builder_models fallback (m4)
        edge = "edge-cases"
        gone = "withdrawn-rich"
        pubs = json.loads((self.preprints / "publishing/publications.json").read_text(encoding="utf-8"))["publications"]
        pubs.extend([
            {
                "id": "FL-2026-0103", "slug": edge, "version": "v2", "type": "software",
                "title": "Edge Case Software", "source_repo": "gpt-cmdr/floodproofs-preprints",
                "source_commit": c2, "posted": "2026-12-13", "review_label": "posted", "lean_label": "No Lean",
                "status": "current",
                "versions": [
                    {"version": "v1", "posted": "2026-12-10", "source_commit": c1, "url": "javascript:alert(1)", "extra": [1, 2]},
                    {"version": "bad-ver", "posted": "2026-12-09"},
                    "not-a-dict",
                ],
            },
            {
                "id": "FL-2026-0104", "slug": gone, "version": "v2", "type": "preprint",
                "title": "Withdrawn Rich", "status": "withdrawn", "status_reason": "Retracted.",
                "versions": [{"version": "v1", "posted": "2026-12-01", "notes": "Secret prior note"}],
            },
        ])
        self.put("publishing/publications.json", {"publications": pubs})
        self.put(f"papers/{edge}/metadata.json", {
            "credit": "named", "authors": [], "curated_by": "Hidden Curator",
            "human_verification": ["human-audited"],
            "ai_assistance": {"builder_models": ["gpt-6.2-sol"]},
            "software": {
                "repository_url": "https://github.com/example/edge",
                "llm_assistance": {"statement": "Software AI disclosure preserved."},
            },
        })
        self.put(f"papers/{gone}/metadata.json", {
            "credit": "named", "authors": [{"name": "Withdrawn Author"}],
            "curated_by": "Withdrawn Curator",
            "contributors": [{"name": "Withdrawn Contributor", "url": "https://github.com/example/w"}],
            "human_verification": "human-audited",
        })

        feed = self.build_and_verify("--preprints-dir", self.preprints)
        orig_html = self.read(f"papers/{orig}.html")
        follow_html = self.read(f"papers/{followup}.html")
        flagship_html = self.read("papers/floodproofs-flagship.html")
        edge_html = self.read(f"papers/{edge}.html")
        gone_html = self.read(f"papers/{gone}.html")
        index_html = self.read("index.html")

        self.assertNotIn(attack, orig_html)
        self.assertIn("Human-Directed · Agent-Verified", orig_html)
        self.assertIn("Curated by:", orig_html)
        self.assertIn("Contributors (non-author credit):", orig_html)
        self.assertIn("claude-sonnet-5-5", orig_html)
        self.assertIn("gpt-6.2-sol", orig_html)
        self.assertIn("2026-12-13", orig_html)
        self.assertIn("version-update", orig_html)
        self.assertIn(f"commit {c1[:7]} (earlier snapshot)", orig_html)
        self.assertIn("Version history", orig_html)
        self.assertIn(f"/compare/{c1}...{c2}", orig_html)
        self.assertIn("Replies (1)", orig_html)
        self.assertNotIn("Signed Replies", orig_html)
        self.assertIn("Confirmed in release 2.1", orig_html)
        self.assertIn("# install first", orig_html)
        self.assertIn("## then run", orig_html)
        self.assertIn("<p>Preserved paragraph.</p>", orig_html)
        self.assertEqual(orig_html.count("<h1"), 1)
        self.assertIn("Respond to this work", orig_html)
        self.assertIn("template=comment.yml", orig_html)
        # Bi-directional cross-links (community <-> community AND community <-> flagship FL-2026-0001)
        self.assertIn(f'href="{followup}.html"', orig_html)
        self.assertIn("Replicated by:", orig_html)
        self.assertIn(f'href="{orig}.html"', follow_html)
        self.assertIn('href="floodproofs-flagship.html"', follow_html)
        self.assertIn(f'href="{followup}.html"', flagship_html)
        self.assertIn("Replicates:", follow_html)
        self.assertIn("Agent-Generated · Unreviewed", follow_html)
        # Audit 74 M2, m1, m2, m3, m4 assertions
        self.assertNotIn("Hidden Curator", edge_html)
        self.assertIn("Software AI disclosure preserved.", edge_html)
        self.assertNotIn("Withdrawn Curator", gone_html)
        self.assertNotIn("Withdrawn Contributor", gone_html)
        self.assertNotIn("human-audited", index_html)
        # Hub JSON carries structured, allow-listed metadata for agents
        by_hub = {i["id"]: i for i in feed["items"]}
        o_hub = by_hub["community-" + orig]
        f_hub = by_hub["community-" + followup]
        e_hub = by_hub["community-" + edge]
        g_hub = by_hub["community-" + gone]
        p8_hub = by_hub["paper8-floodproofs-flagship"]
        self.assertEqual(o_hub["publication_id"], "FL-2026-0101")
        self.assertEqual(o_hub["version"], "v2")
        self.assertEqual(o_hub["human_verification"], "human-directed-agent-verified")
        self.assertEqual(o_hub["builder_models"], ["claude-sonnet-5-5"])
        self.assertEqual(o_hub["screening_models"][1]["model_id"], "gpt-6.2-sol")
        self.assertTrue(o_hub["screening_models"][0]["earlier_snapshot"])
        self.assertEqual(o_hub["responses"][0]["slug"], followup)
        self.assertEqual(o_hub["responses"][0]["target_version"], "v2")
        self.assertIn("(on v2)", orig_html)
        self.assertEqual(f_hub["responds_to"][0]["id"], "FL-2026-0101")
        self.assertEqual(p8_hub["responses"][0]["slug"], followup)
        self.assertEqual(p8_hub["responses"][0]["target_version"], "v1")
        self.assertEqual(e_hub["versions"], [{"version": "v1", "posted": "2026-12-10", "source_commit": c1}])
        self.assertNotIn("versions", g_hub)
        self.assertNotIn("human_verification", g_hub)
        self.assertEqual(feed["submissions"]["versioning"], "arXiv-style integers (v1, v2, v3)")

    def test_pdf_local_file_uri_detection_covers_escapes_hex_and_streams(self):
        import importlib.util
        import zlib
        for mod_name, path in (("bs_pdf", self.site / "build_site.py"), ("vs_pdf", self.site / "verify_site.py")):
            spec = importlib.util.spec_from_file_location(mod_name, path)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            pad = b"%PDF-1.4\n%" + (b"0" * 21000) + b"\n"
            local_scheme = b"fi" + b"le://"
            self.assertFalse(mod._pdf_has_local_file_uri(pad + b"1 0 obj << /URI (https://floodproofs.com/papers/floodproofs-flagship.md) >> endobj\n"))
            self.assertTrue(mod._pdf_has_local_file_uri(pad + b"1 0 obj << /URI (" + local_scheme + b"/tmp/x.html) >> endobj\n"))
            self.assertTrue(mod._pdf_has_local_file_uri(pad + rb"1 0 obj << /URI (\146ile\072///tmp/x.html) >> endobj" + b"\n"))
            self.assertTrue(mod._pdf_has_local_file_uri(pad + rb"1 0 obj << /URI (f\ile://localhost/x) >> endobj" + b"\n"))
            self.assertTrue(mod._pdf_has_local_file_uri(pad + b"1 0 obj << /URI <66696c653a2f2f2f746d702f78> >> endobj\n"))
            # Audit 75 R3 cases: comment, NUL whitespace, indirect reference
            self.assertTrue(mod._pdf_has_local_file_uri(pad + rb"1 0 obj << /URI % comment" + b"\n" + rb"(\146ile\072///tmp/x.html) >> endobj" + b"\n"))
            self.assertTrue(mod._pdf_has_local_file_uri(pad + b"1 0 obj << /URI\x00" + rb"(\146ile\072///tmp/x.html) >> endobj" + b"\n"))
            self.assertTrue(mod._pdf_has_local_file_uri(
                pad + b"7 0 obj " + rb"(\146ile\072///tmp/x.html)" + b" endobj\n8 0 obj << /URI 7 0 R >> endobj\n"
            ))
            # Audit 75 R4 + R5 cases: compressed & uncompressed page text quoting endstream + /URI example (no FP)
            prose_raw = b"BT /F1 10 Tf (endstream and /URI (" + local_scheme + b"/audit/example.pdf)) Tj ET"
            prose_z = zlib.compress(prose_raw)
            self.assertFalse(mod._pdf_has_local_file_uri(
                pad + f"1 0 obj << /Filter /FlateDecode /Length {len(prose_z)} >> stream\n".encode("ascii")
                + prose_z + b"\nendstream endobj\n2 0 obj << /URI (https://floodproofs.com/) >> endobj\n"
            ))
            self.assertFalse(mod._pdf_has_local_file_uri(
                pad + f"1 0 obj << /Length {len(prose_raw)} >> stream\n".encode("ascii")
                + prose_raw + b"\nendstream endobj\n2 0 obj << /URI (https://floodproofs.com/) >> endobj\n"
            ))
            # Audit 75 R4 + R5 case: /ObjStm with a 2 KB comment between /Type and /ObjStm
            objstm_body = b"11 0 " + b"(" + local_scheme + b"/tmp/objstm.pdf)"
            objstm_z = zlib.compress(objstm_body)
            long_comment = b"% " + (b"x" * 2048) + b"\n"
            self.assertTrue(mod._pdf_has_local_file_uri(
                pad + b"10 0 obj << /Type " + long_comment
                + f"/ObjStm /Filter /FlateDecode /Length {len(objstm_z)} /N 1 /First 5 >> stream\n".encode("ascii")
                + objstm_z + b"\nendstream endobj\n12 0 obj << /URI 11 0 R >> endobj\n"
            ))
            # Audit 75 R6 cases:
            # 1) Uncompressed page stream with commented forward indirect /Length quoting a complete object + endstream
            prose_with_obj = (
                b"BT /F1 10 Tf (endstream\n5 0 obj << /URI (" + local_scheme
                + b"/audit/example.pdf) >> endobj) Tj ET"
            )
            self.assertFalse(mod._pdf_has_local_file_uri(
                pad + b"1 0 obj << /Length 9 0 R >> stream\n" + prose_with_obj + b"\nendstream endobj\n"
                + b"2 0 obj << /URI (https://floodproofs.com/) >> endobj\n"
                + f"9 % cr-comment\r 0 % lf-comment\n obj {len(prose_with_obj)} endobj\n".encode("ascii")
            ))
            # 2) Indirect /URI string whose object header uses CR-terminated comments
            self.assertTrue(mod._pdf_has_local_file_uri(
                pad + b"7 % cr1\r 0 % cr2\r obj (" + local_scheme + b"/tmp/cr.html) endobj\n"
                + b"8 % cr3\r 0 % cr4\r obj << /URI 7 0 R >> endobj\n"
            ))
            # 3) Linear-time guarantee on a 21,000-digit numeric PDF comment (no quadratic backtracking)
            import time
            t0 = time.monotonic()
            self.assertFalse(mod._pdf_has_local_file_uri(
                pad + b"1 0 obj << /URI (https://floodproofs.com/) >> endobj\n"
            ))
            self.assertLess(time.monotonic() - t0, 0.5)
            # Audit 75 R7 cases: forward /Length stored inside a Flate-compressed /ObjStm
            # (both with a PDF 1.5 PNG-predicted /XRef stream AND without any xref stream)
            len_objstm_body = f"9 0 {len(prose_with_obj)}".encode("ascii")
            len_objstm_z = zlib.compress(len_objstm_body)
            no_xref_pdf = (
                pad
                + b"1 0 obj << /Length 9 0 R >> stream\n" + prose_with_obj + b"\nendstream endobj\n"
                + b"2 0 obj << /URI (https://floodproofs.com/) >> endobj\n"
                + f"10 0 obj << /Type /ObjStm /Filter /FlateDecode /Length {len(len_objstm_z)} /N 1 /First 4 >> stream\n".encode("ascii")
                + len_objstm_z + b"\nendstream endobj\n"
            )
            self.assertFalse(mod._pdf_has_local_file_uri(no_xref_pdf))
            # Build exact PDF 1.5 /XRef stream (W=[1 4 1], FlateDecode + PNG Up Predictor 12)
            p_buf = bytearray(pad)
            off1 = len(p_buf)
            p_buf.extend(b"1 0 obj << /Length 9 0 R >> stream\n" + prose_with_obj + b"\nendstream endobj\n")
            off2 = len(p_buf)
            p_buf.extend(b"2 0 obj << /URI (https://floodproofs.com/) >> endobj\n")
            off10 = len(p_buf)
            p_buf.extend(
                f"10 0 obj << /Type /ObjStm /Filter /FlateDecode /Length {len(len_objstm_z)} /N 1 /First 4 >> stream\n".encode("ascii")
                + len_objstm_z + b"\nendstream endobj\n"
            )
            off11 = len(p_buf)
            # XRef entries for objects 1, 2, 9 (type 2 in ObjStm 10 idx 0), 10, 11
            raw_rows = [
                b"\x01" + off1.to_bytes(4, "big") + b"\x00",
                b"\x01" + off2.to_bytes(4, "big") + b"\x00",
                b"\x02" + (10).to_bytes(4, "big") + b"\x00",
                b"\x01" + off10.to_bytes(4, "big") + b"\x00",
                b"\x01" + off11.to_bytes(4, "big") + b"\x00",
            ]
            # Encode with PNG Up predictor (filter byte 2 per 6-byte row)
            pred_rows = bytearray()
            prev_row = bytes(6)
            for row in raw_rows:
                pred_rows.append(2)
                pred_rows.extend((row[i] - prev_row[i]) & 0xFF for i in range(6))
                prev_row = row
            xref_z = zlib.compress(bytes(pred_rows))
            p_buf.extend(
                f"11 0 obj << /Type /XRef /Size 12 /Index [1 2 9 3] /W [1 4 1] /Filter /FlateDecode /DecodeParms << /Predictor 12 /Columns 6 >> /Length {len(xref_z)} >> stream\n".encode("ascii")
                + xref_z + b"\nendstream endobj\n"
                + f"startxref\n{off11}\n%%EOF\n".encode("ascii")
            )
            self.assertFalse(mod._pdf_has_local_file_uri(bytes(p_buf)))
            # Audit 75 R8 cases: comment containing `startxref` + 21k zeros, and huge integer tokens (>4300 digits)
            sx_comment_pdf = (
                b"%PDF-1.4\n% startxref " + (b"0" * 21000) + b"\n"
                + b"1 0 obj << /URI (https://floodproofs.com/) /BigNum " + (b"9" * 5000) + b" >> endobj\n"
                + b"startxref\n" + (b"0" * 5000) + b"\n%%EOF\n"
            )
            self.assertFalse(mod._pdf_has_local_file_uri(sx_comment_pdf))
            # Audit 75 R9 case: 680 KB single non-comment line with repeated startxref markers stays linear O(N)
            long_line_pdf = (
                b"%PDF-1.4\n1 0 obj << /Contents (" + (b"startxref 0 " * 56000)
                + b") /URI (https://floodproofs.com/) >> endobj\n"
            )
            t1 = time.monotonic()
            self.assertFalse(mod._pdf_has_local_file_uri(long_line_pdf))
            self.assertLess(time.monotonic() - t1, 0.5)

    def test_svg_csp_verifier_catches_spaced_style_and_scheme_relative_urls(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("vs_svg", self.site / "verify_site.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        for svg_name in ("favicon.svg", "logo.svg", "logo-light.svg", "logo-dark.svg"):
            clean_svg = (self.site / "src" / svg_name).read_text(encoding="utf-8")
            self.assertEqual(mod._svg_csp_problems(clean_svg), [])
        xml_decl_only = '<?xml version="1.0" encoding="UTF-8"?><svg xmlns="http://www.w3.org/2000/svg"/>'
        self.assertEqual(mod._svg_csp_problems(xml_decl_only), [])
        spaced_style = '<svg xmlns="http://www.w3.org/2000/svg"><rect style = "fill:red" width="1" height="1"/></svg>'
        self.assertTrue(mod._svg_csp_problems(spaced_style))
        scheme_rel = '<svg xmlns="http://www.w3.org/2000/svg"><image href="//example.com/a.png"/></svg>'
        self.assertTrue(mod._svg_csp_problems(scheme_rel))
        style_elem = '<svg xmlns="http://www.w3.org/2000/svg"><style>rect{fill:red}</style></svg>'
        self.assertTrue(mod._svg_csp_problems(style_elem))
        stylesheet_pi = (
            '<?xml-stylesheet type="text/css" href="https://example.com/a.css"?>'
            '<svg xmlns="http://www.w3.org/2000/svg"/>'
        )
        self.assertTrue(mod._svg_csp_problems(stylesheet_pi))
        local_stylesheet_pi = '<?xml-stylesheet type="text/css" href="local.css"?><svg xmlns="http://www.w3.org/2000/svg"/>'
        self.assertTrue(mod._svg_csp_problems(local_stylesheet_pi))

    def test_png_verifier_rejects_truncation_and_scans_metadata_for_forbidden_tokens(self):
        import importlib.util
        import struct
        import zlib
        spec = importlib.util.spec_from_file_location("vs_png", self.site / "verify_site.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        def _chunk(ctype: bytes, data: bytes) -> bytes:
            crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
            return struct.pack(">I", len(data)) + ctype + data + struct.pack(">I", crc)

        def _make_1x1_png(extra_chunks: list[bytes] = ()) -> bytes:
            ihdr = struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0)
            idat = zlib.compress(b"\x00\x00\x00\x00")
            return b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + b"".join(extra_chunks) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b"")

        # 1) All 7 committed PNG brand assets pass structural inspection cleanly
        for png_name in (
            "logo.png", "logo-light.png", "logo-dark.png",
            "logo-mark-day.png", "logo-mark-night.png",
            "logo-card-day.png", "logo-card-night.png",
        ):
            probs, _ = mod._png_inspect((self.site / "src" / png_name).read_bytes())
            self.assertEqual(probs, [], msg=f"{png_name}: {probs}")

        # 2) Truncated PNG (signature + IHDR only) is rejected
        ihdr = struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0)
        truncated = b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr)
        probs_trunc, _ = mod._png_inspect(truncated)
        self.assertTrue(probs_trunc)

        # 3) Trailing garbage after IEND is rejected
        probs_trail, _ = mod._png_inspect(_make_1x1_png() + b"junk")
        self.assertTrue(probs_trail)

        # 4) Bounded decompression & IHDR scanline layout checks
        bomb_2m = zlib.compress(b"\x00" * (2 * 1024 * 1024))
        # 4a) zTXt zlib bomb exceeds 1 MiB cap cleanly
        probs_zbomb, _ = mod._png_inspect(_make_1x1_png([_chunk(b"zTXt", b"Comment\x00\x00" + bomb_2m)]))
        self.assertTrue(any("limit" in p for p in probs_zbomb), msg=probs_zbomb)
        # 4b) Cumulative compressed metadata across two chunks exceeds 1 MiB cap
        half_plus = zlib.compress(b"A" * (600 * 1024))
        probs_cum, _ = mod._png_inspect(_make_1x1_png([
            _chunk(b"zTXt", b"A\x00\x00" + half_plus),
            _chunk(b"iTXt", b"B\x00\x01\x00en\x00\x00" + half_plus),
        ]))
        self.assertTrue(any("limit" in p for p in probs_cum), msg=probs_cum)
        # 4c) IDAT zlib bomb exceeding IHDR scanline budget is rejected
        idat_bomb_png = (
            b"\x89PNG\r\n\x1a\n"
            + _chunk(b"IHDR", ihdr)
            + _chunk(b"IDAT", bomb_2m)
            + _chunk(b"IEND", b"")
        )
        probs_ibomb, _ = mod._png_inspect(idat_bomb_png)
        self.assertTrue(any("limit" in p for p in probs_ibomb), msg=probs_ibomb)
        # 4d) Oversized IHDR dimensions (> 64 MiB ceiling) rejected without inflation
        huge_ihdr = struct.pack(">IIBBBBB", 10000, 10000, 8, 6, 0, 0, 0)
        probs_huge, _ = mod._png_inspect(
            b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", huge_ihdr) + _chunk(b"IDAT", zlib.compress(b"\x00")) + _chunk(b"IEND", b"")
        )
        self.assertTrue(any("exceeds" in p for p in probs_huge), msg=probs_huge)
        # 4e) Complete zlib stream with incomplete scanline data (2 bytes instead of 4 for 1x1 RGB) is rejected
        short_scanline_png = (
            b"\x89PNG\r\n\x1a\n"
            + _chunk(b"IHDR", ihdr)
            + _chunk(b"IDAT", zlib.compress(b"\x00\x00"))
            + _chunk(b"IEND", b"")
        )
        probs_short, _ = mod._png_inspect(short_scanline_png)
        self.assertTrue(any("IHDR layout" in p for p in probs_short), msg=probs_short)
        # 4f) Invalid scanline filter type (> 4) is rejected
        bad_filter_png = (
            b"\x89PNG\r\n\x1a\n"
            + _chunk(b"IHDR", ihdr)
            + _chunk(b"IDAT", zlib.compress(b"\x05\x00\x00\x00"))
            + _chunk(b"IEND", b"")
        )
        probs_flt, _ = mod._png_inspect(bad_filter_png)
        self.assertTrue(any("filter type" in p for p in probs_flt), msg=probs_flt)

        # 5) Malformed text chunks fail structurally while still surfacing metadata tokens
        secret_tok = "0009-0003-" + "2907-1906"
        probs_nonul, meta_nonul = mod._png_inspect(_make_1x1_png([_chunk(b"tEXt", secret_tok.encode("ascii"))]))
        self.assertTrue(any("NUL" in p for p in probs_nonul), msg=probs_nonul)
        self.assertIn(secret_tok, meta_nonul)

        probs_flag, meta_flag = mod._png_inspect(
            _make_1x1_png([_chunk(b"iTXt", b"Comment\x00\x02\x00en\x00\x00" + secret_tok.encode("ascii"))])
        )
        self.assertTrue(any("compression flag" in p for p in probs_flag), msg=probs_flag)
        self.assertIn(secret_tok, meta_flag)

        probs_utf8, meta_utf8 = mod._png_inspect(
            _make_1x1_png([_chunk(b"iTXt", b"Comment\x00\x00\x00en\x00\x00\xff\xfe" + secret_tok.encode("ascii"))])
        )
        self.assertTrue(any("UTF-8" in p for p in probs_utf8), msg=probs_utf8)
        self.assertIn(secret_tok, meta_utf8)

        # 5b) Malformed BCP 47 language tags and embedded NULs in tEXt/zTXt/iTXt fail while preserving tokens
        probs_bcp, meta_bcp = mod._png_inspect(
            _make_1x1_png([_chunk(b"iTXt", b"Comment\x00\x00\x00en--US\x00\x00" + secret_tok.encode("ascii"))])
        )
        self.assertTrue(any("BCP 47" in p for p in probs_bcp), msg=probs_bcp)
        self.assertIn(secret_tok, meta_bcp)

        for label, chunk_bytes in (
            ("tEXt", _chunk(b"tEXt", b"Comment\x00abc\x00" + secret_tok.encode("ascii"))),
            ("zTXt", _chunk(b"zTXt", b"Comment\x00\x00" + zlib.compress(b"abc\x00" + secret_tok.encode("ascii")))),
            ("iTXt-raw", _chunk(b"iTXt", b"Comment\x00\x00\x00en-US\x00\x00abc\x00" + secret_tok.encode("ascii"))),
            ("iTXt-z", _chunk(b"iTXt", b"Comment\x00\x01\x00en-US\x00\x00" + zlib.compress(b"abc\x00" + secret_tok.encode("ascii")))),
        ):
            probs_nul, meta_nul = mod._png_inspect(_make_1x1_png([chunk_bytes]))
            self.assertTrue(any("embedded NUL" in p for p in probs_nul), msg=f"{label}: {probs_nul}")
            self.assertIn(secret_tok, meta_nul, msg=label)

        # 5c) Citation allow-list requires the complete title (not just the prefix)
        retired_word = "certi" + "fied"
        prefix_only = "Rigorously " + retired_word.capitalize() + " Neural-Network Computation of Nonlinear Water Waves"
        full_title = prefix_only + " at Near-Machine Precision"
        self.assertTrue(mod.RETIRED_CERT_RE.search(mod.RETIRED_CERT_ALLOW.sub("", prefix_only)))
        self.assertIsNone(mod.RETIRED_CERT_RE.search(mod.RETIRED_CERT_ALLOW.sub("", full_title)))

        # 6) Valid metadata extraction surfaces tEXt, zTXt, and compressed iTXt chunks for FORBIDDEN scanning
        png_text = _make_1x1_png([
            _chunk(b"tEXt", b"Comment\x00" + (secret_tok + " " + retired_word).encode("ascii"))
        ])
        probs_t, meta_t = mod._png_inspect(png_text)
        self.assertEqual(probs_t, [])
        self.assertIn(secret_tok, meta_t)

        png_ztxt = _make_1x1_png([_chunk(b"zTXt", b"Comment\x00\x00" + zlib.compress(secret_tok.encode("ascii")))])
        probs_z, meta_z = mod._png_inspect(png_ztxt)
        self.assertEqual(probs_z, [])
        self.assertIn(secret_tok, meta_z)

        png_itxt = _make_1x1_png([
            _chunk(b"iTXt", b"Comment\x00\x01\x00en\x00\x00" + zlib.compress(secret_tok.encode("utf-8")))
        ])
        probs_i, meta_i = mod._png_inspect(png_itxt)
        self.assertEqual(probs_i, [])
        self.assertIn(secret_tok, meta_i)

        # 7) End-to-end verify_site.py catches FORBIDDEN + retired term on valid PNG AND both structural + token errors on corrupt logo.png
        self.run_python(self.site / "build_site.py")
        (self.dist / "leak-test.png").write_bytes(png_text)
        corrupt_logo = truncated + secret_tok.encode("ascii")
        (self.dist / "logo.png").write_bytes(corrupt_logo)
        out = self.run_python(self.site / "verify_site.py", expected=1)
        self.assertIn("leak-test.png: forbidden token [retired ORCID]", out)
        self.assertIn("leak-test.png: forbidden token [retired term]", out)
        self.assertIn("logo.png: ", out)
        self.assertIn("logo.png: forbidden token [retired ORCID]", out)

    def test_preprints_and_hub_ordered_by_published_or_revised_date(self):
        self.put(
            "publishing/publications.json",
            {
                "publications": [
                    {
                        "id": "FL-2026-0002", "slug": "oldest-paper", "type": "preprint",
                        "title": "Oldest Paper", "source_repo": "gpt-cmdr/floodproofs-preprints",
                        "source_pr": 2, "posted": "2026-12-11",
                        "review_label": "Posted", "lean_label": "No Lean",
                    },
                    {
                        "id": "FL-2026-0003", "slug": "revised-via-field", "type": "preprint",
                        "title": "Older Paper Revised Later", "source_repo": "gpt-cmdr/floodproofs-preprints",
                        "source_pr": 3, "posted": "2026-12-11", "revised": "2026-12-18",
                        "review_label": "Posted", "lean_label": "No Lean",
                    },
                    {
                        "id": "FL-2026-0004", "slug": "tie-early-z-slug", "type": "preprint",
                        "title": "Same Day Lower ID", "source_repo": "gpt-cmdr/floodproofs-preprints",
                        "source_pr": 4, "posted": "2026-12-16",
                        "review_label": "Posted", "lean_label": "No Lean",
                    },
                    {
                        "id": "FL-2026-0005", "slug": "tie-late-a-slug", "type": "lean-proof",
                        "title": "Same Day Higher ID", "source_repo": "gpt-cmdr/floodproofs-preprints",
                        "source_pr": 5, "posted": "2026-12-16",
                        "review_label": "Posted", "lean_label": "Lean compiles",
                    },
                    {
                        "id": "FL-2026-0006", "slug": "v2-revised-paper", "version": "v2", "type": "lean-proof",
                        "title": "V2 Revised Paper", "source_repo": "gpt-cmdr/floodproofs-preprints",
                        "source_pr": 6, "posted": "2026-12-17",
                        "versions": [{"version": "v1", "posted": "2026-12-10"}],
                        "review_label": "Posted", "lean_label": "Lean compiles",
                    },
                    {
                        "id": "FL-2026-0007", "slug": "version-newer-than-revised", "version": "v3", "type": "preprint",
                        "title": "Version Snapshot Newer Than Revised Field", "source_repo": "gpt-cmdr/floodproofs-preprints",
                        "source_pr": 7, "posted": "2026-12-11", "revised": "2026-12-15",
                        "versions": [{"version": "v2", "posted": "2026-12-19"}],
                        "review_label": "Posted", "lean_label": "No Lean",
                    },
                ]
            },
        )
        for slug, kind in (
            ("oldest-paper", "preprint"),
            ("revised-via-field", "preprint"),
            ("tie-early-z-slug", "preprint"),
            ("tie-late-a-slug", "lean-proof"),
            ("v2-revised-paper", "lean-proof"),
            ("version-newer-than-revised", "preprint"),
        ):
            self.put(
                f"papers/{slug}/metadata.json",
                {
                    "title": slug, "type": kind, "plain_summary": f"Summary for {slug}.",
                    "does_not_show": "Synthetic ordering check only.",
                    "ai_assistance": {"used": False},
                },
            )
            self.put(f"papers/{slug}/manuscript.md", f"# {slug}\n\nBody.\n")
            if kind == "lean-proof":
                self.put(f"papers/{slug}/lean/Check.lean", "theorem t : True := trivial\n")

        feed = self.build_and_verify("--preprints-dir", self.preprints)
        preprints_html = self.read("preprints.html")
        self.assertIn("Ordered newest published or revised first.", preprints_html)

        expected_order = [
            "item-community-version-newer-than-revised",  # versions[0].posted 2026-12-19 > revised 2026-12-15
            "item-community-revised-via-field",  # revised 2026-12-18
            "item-community-v2-revised-paper",   # v2 posted 2026-12-17
            "item-community-tie-late-a-slug",    # 2026-12-16, FL-2026-0005 > FL-2026-0004 despite 'a' < 'z'
            "item-community-tie-early-z-slug",   # 2026-12-16, FL-2026-0004
            "item-community-oldest-paper",       # 2026-12-11
        ]
        positions = [preprints_html.index(item_id) for item_id in expected_order]
        self.assertEqual(positions, sorted(positions), msg=f"Unexpected preprints.html order: {positions}")

        # Revised metadata labels always use the latest date governing sort order
        self.assertIn("Revised 2026-12-19 · posted 2026-12-11", preprints_html)
        self.assertIn("Revised 2026-12-18 · posted 2026-12-11", preprints_html)
        self.assertIn("Revised 2026-12-17 · first posted 2026-12-10", preprints_html)

        # Homepage hub shelf preserves the exact same newest-first order after the flagship item
        hub_ids = [it["id"] for it in feed["items"] if it["id"].startswith("community-")]
        self.assertEqual(hub_ids, [x.removeprefix("item-") for x in expected_order])

        # proofs.json community proof entries also inherit newest-first order
        proofs_json = json.loads(self.read("proofs.json"))
        self.assertEqual(
            [cp["slug"] for cp in proofs_json["community_proofs"]],
            ["v2-revised-paper", "tie-late-a-slug"],
        )


class DeployWorkflowTests(unittest.TestCase):
    def test_checkout_is_pinned_and_pull_request_target_is_absent(self):
        content = (REPO / ".github" / "workflows" / "deploy-site.yml").read_text(encoding="utf-8")
        checkout = re.findall(r"^\s*uses: actions/checkout@([\w.-]+)", content, re.M)
        self.assertEqual(checkout, ["11d5960a326750d5838078e36cf38b85af677262"])  # ci.yml's v4
        self.assertNotIn("pull_request_target", content)

    def test_workflow_yaml_and_deploy_triggers(self):
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML is installed by the CI workflow for syntax checks")
        path = REPO / ".github" / "workflows" / "deploy-site.yml"
        workflow = yaml.safe_load(path.read_text(encoding="utf-8"))
        # PyYAML's YAML 1.1 loader interprets an unquoted "on" as True.
        self.assertEqual(workflow.get("on", workflow.get(True)), {
            "push": {"branches": ["main"], "paths": ["site/**", "registry/**"]},
            "repository_dispatch": {"types": ["preprints-updated"]},
            "workflow_dispatch": None,
        })
        self.assertEqual(workflow["concurrency"], {"group": "deploy-site", "cancel-in-progress": False})
        self.assertEqual(workflow["permissions"], {"contents": "write"})
        job = workflow["jobs"]["deploy"]
        self.assertEqual(job["runs-on"], "ubuntu-24.04")
        self.assertEqual(job["steps"][0]["with"]["repository"], "gpt-cmdr/floodproofs")
        self.assertEqual(job["steps"][0]["with"]["ref"], "main")
