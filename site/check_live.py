#!/usr/bin/env python3
"""Check deployed pages for HTTP 200 and the strict security policy."""

from __future__ import annotations

import argparse
import re
import sys
import urllib.error
import urllib.request


SITE = "https://floodproofs.com"
PREPRINTS = "https://github.com/gpt-cmdr/floodproofs-preprints"
FORWARDING_DOMAINS = ("floodsciencepapers.com", "floodscienceproofs.com")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def check_redirects() -> int:
    opener = urllib.request.build_opener(NoRedirect())
    bad = 0
    for domain in FORWARDING_DOMAINS:
        url = "https://" + domain + "/"
        try:
            with opener.open(url, timeout=20) as response:
                status, location = response.status, response.headers.get("Location")
        except urllib.error.HTTPError as exc:
            with exc:
                status, location = exc.code, exc.headers.get("Location")
        except urllib.error.URLError as exc:
            print("FAIL %s: %s" % (url, exc.reason))
            bad += 1
            continue
        ok = status in (301, 308) and location in (SITE, SITE + "/")
        bad += not ok
        print("%s %s %s -> %s" % ("ok  " if ok else "FAIL", status, url, location))
    return bad


def get(url: str) -> tuple[int, str, str]:
    req = urllib.request.Request(url, headers={"User-Agent": "floodproofs-live-check", "Cache-Control": "no-cache"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            return r.status, r.headers.get("Content-Security-Policy", ""), r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.headers.get("Content-Security-Policy", ""), ""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", nargs="?", default=SITE, help="site origin (default: %(default)s)")
    parser.add_argument("--check-redirects", action="store_true",
                        help="check permanent redirects from the forwarding domains to " + SITE)
    parser.add_argument("--check-preprints", action="store_true", help="check the public preprints repository")
    args = parser.parse_args()
    site = args.site.rstrip("/")
    bad = check_redirects() if args.check_redirects else 0
    if args.check_preprints:
        status, _, _ = get(PREPRINTS)
        bad += status != 200
        print("%s %s %s" % ("ok  " if status == 200 else "FAIL", status, PREPRINTS))
    status, _, sitemap = get(site + "/sitemap.xml")
    urls = re.findall(r"<loc>([^<]+)</loc>", sitemap)
    if status != 200 or not urls:
        print("FAIL sitemap.xml: %s" % status)
        return 1
    for url in urls + [site + "/llms.txt", site + "/proofs.json", site + "/factory.json", site + "/feeds/hub.json", site + "/feeds/articles.xml"]:
        if site == SITE and not url.startswith(SITE + "/"):
            print("FAIL sitemap URL outside %s: %s" % (site, url))
            bad += 1
            continue
        status, policy, _ = get(url)
        ok = status == 200 and "default-src 'none'" in policy and "unsafe" not in policy
        bad += not ok
        print("%s %s %s" % ("ok  " if ok else "FAIL", status, url))
    f_status, _, factory_body = get(site + "/factory")
    css_match = re.search(r'<link rel="stylesheet" href="(/style\.css[^"]*)"', factory_body) if f_status == 200 else None
    if not css_match:
        print("FAIL %s/factory missing stylesheet link (status %s)" % (site, f_status))
        bad += 1
    else:
        css_url = site + css_match.group(1)
        status, _, css_body = get(css_url)
        ok = status == 200 and ".fp-box" in css_body and ".pipeline-figure" in css_body
        bad += not ok
        print("%s %s %s (factory CSS rules present)" % ("ok  " if ok else "FAIL", status, css_url))
    opener = urllib.request.build_opener(NoRedirect())
    for old_path, target_path in (
        ("/domains", "/proofs"),
        ("/domains.html", "/proofs"),
        ("/methodology", "/factory"),
        ("/methodology.html", "/factory"),
        ("/publications", "/preprints"),
        ("/publications.html", "/preprints"),
    ):
        url = site + old_path
        try:
            with opener.open(urllib.request.Request(url, headers={"User-Agent": "floodproofs-live-check"}), timeout=20) as resp:
                status, location = resp.status, resp.headers.get("Location")
        except urllib.error.HTTPError as exc:
            with exc:
                status, location = exc.code, exc.headers.get("Location")
        except urllib.error.URLError as exc:
            print("FAIL %s: %s" % (url, exc.reason))
            bad += 1
            continue
        ok = status in (301, 308) and location in (target_path, site + target_path)
        bad += not ok
        print("%s %s %s -> %s" % ("ok  " if ok else "FAIL", status, url, location))
    for path in ("/no-such-page", "/_headers", "/_redirects"):
        status, _, _ = get(site + path)
        bad += status != 404
        print("%s %s %s (must be 404)" % ("ok  " if status == 404 else "FAIL", status, path))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
