#!/usr/bin/env python3
"""List the `core` and `alloc` functions behind the extracted code (stdlib only; `python -I -B`).

    external_calls.py LLBC            print the list
    external_calls.py LLBC --check    compare it with evidence/external_calls.txt

LLBC is the file that Charon writes. It is not committed; `regen_extract.py --keep` leaves one behind.
Its SHA-256 must be the one in `spec/extract.lock`.

A function counts as **direct** if the body of a function of this crate calls it, and as **declared**
if Charon has a declaration for it, which adds the methods of the trait instances in use. Functions
of one name on different types (`u16::wrapping_add`, `u32::wrapping_add`) count separately. Aeneas
writes an axiom into `spec/generated/FunsExternal_Template.lean` for each function that its library
has no model for; these are marked `*`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys

PACK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CRATE = "terrio_codec"
TYPES = {"Adt", "TypeVar", "Scalar", "Never", "Ref", "RawPtr", "TraitType", "Array", "Slice"}


class Unexpected(Exception):
    """The file holds something that this reader does not know. It never guesses."""


def only(x: dict) -> tuple:
    if not isinstance(x, dict) or len(x) != 1:
        raise Unexpected("not a tagged value: %s" % json.dumps(x)[:120])
    return next(iter(x.items()))


class Names:
    """Readable names of the declarations in one LLBC file."""

    def __init__(self, translated: dict):
        self.funs = {f["def_id"]: f for f in translated["fun_decls"] if f}
        self.adts = {f["def_id"]: f for f in translated["type_decls"] if f}
        self.traits = {f["def_id"]: f for f in translated["trait_decls"] if f}
        self.impls = {f["def_id"]: f for f in translated["trait_impls"] if f}
        self.shared: dict[int, object] = {}
        self._collect(translated)

    def _collect(self, x) -> None:
        """Charon writes a type once, with a number, and only the number afterwards."""
        if isinstance(x, dict):
            v = x.get("Value")
            if len(x) == 1 and isinstance(v, list) and len(v) == 2:
                tag = v[1] if isinstance(v[1], str) else next(iter(v[1]), None) if len(v[1]) == 1 else None
                if tag in TYPES and self.shared.setdefault(v[0], v[1]) != v[1]:
                    raise Unexpected("two types with the number %d" % v[0])
            for y in x.values():
                self._collect(y)
        elif isinstance(x, list):
            for y in x:
                self._collect(y)

    def type(self, x, scope: dict) -> str:
        if isinstance(x, dict) and "Deduplicated" in x:
            x = self.shared[x["Deduplicated"]]
        elif isinstance(x, dict) and "Value" in x:
            x = x["Value"][1]
        if x == "Never":
            return "!"
        tag, v = only(x)
        if tag == "Scalar":
            kind, w = only(v) if isinstance(v, dict) else (v, None)
            return (only(w)[1] if isinstance(w, dict) else w or kind).lower()
        if tag == "TypeVar":
            return self.variable(v, scope["types"])
        if tag == "Slice":
            return "[%s]" % self.type(v[0], scope)
        if tag == "Array":
            return "[%s; %s]" % (self.type(v[0], scope), self.constant(v[1], scope))
        if tag == "Ref":
            return "&%s%s" % ("mut " if v[2] == "Mut" else "", self.type(v[1], scope))
        if tag == "RawPtr":
            return "*%s %s" % ("mut" if v[1] == "Mut" else "const", self.type(v[0], scope))
        if tag == "Adt":
            args = [self.type(a, scope) for a in v["generics"]["types"]]
            args += [self.constant(a, scope) for a in v["generics"]["const_generics"]]
            name = self.path(self.adts[v["id"]]).split("::")[-1]
            return "(%s)" % ", ".join(args) if name.startswith("Tuple") else name + ("<%s>" % ", ".join(args) if args else "")
        raise Unexpected("type %s" % tag)

    @staticmethod
    def variable(v: dict, names: list) -> str:
        tag, i = only(v)
        if tag not in ("Bound", "Free") or (tag == "Bound" and i[0] != 0):
            raise Unexpected("variable %s" % json.dumps(v))
        return names[i[1] if tag == "Bound" else i]

    def constant(self, x, scope: dict) -> str:
        if "Value" in x:
            x = x["Value"][1]
        if "kind" not in x:
            raise Unexpected("constant %s" % json.dumps(x)[:120])
        tag, v = only(x["kind"])
        if tag == "Var":
            return self.variable(v, scope["consts"])
        if tag == "Integer":
            return only(v)[1][1]
        raise Unexpected("constant %s" % tag)

    @staticmethod
    def scope(generics: dict) -> dict:
        return {"types": [g["name"] for g in generics["types"]], "consts": [g["name"] for g in generics["const_generics"]]}

    def path(self, item: dict) -> str:
        out = []
        for part in item["item_meta"]["name"]:
            tag, v = only(part)
            if tag == "Ident":
                out.append(v[0] + ("" if v[1] == 0 else "#%d" % v[1]))
            elif tag == "Impl" and "Ty" in v:
                out.append("{%s}" % self.type(v["Ty"]["skip_binder"], self.scope(v["Ty"]["params"])))
            elif tag == "Impl":
                impl = self.impls[v["Trait"]["impl_id"]]
                scope = self.scope(impl["generics"])
                trait = self.traits[impl["impl_trait"]["id"]]
                args = zip(trait["generics"]["types"], impl["impl_trait"]["generics"]["types"], strict=True)
                # Charon turns an associated type into a parameter called `Self_...`; leave it out.
                this, *args = [self.type(a, scope) for g, a in args if not g["name"].startswith("Self_")]
                trait = self.path(trait).split("::")[-1]
                out.append("{%s%s for %s}" % (trait, "<%s>" % ", ".join(args) if args else "", this))
            elif tag == "Builtin":
                out.append(v[0] if isinstance(v[0], str) else "".join(str(y) for y in only(v[0])))
            else:
                raise Unexpected("name part %s" % tag)
        return "::".join(out)


def callees(body, found: set[int]) -> None:
    if isinstance(body, dict):
        fn = body.get("func")
        if isinstance(fn, dict):
            kind = fn.get("Regular", {}).get("kind", {})
            if not isinstance(kind.get("Fun"), int):
                raise Unexpected("call %s" % json.dumps(fn)[:160])
            found.add(kind["Fun"])
        for x in body.values():
            callees(x, found)
    elif isinstance(body, list):
        for x in body:
            callees(x, found)


def without_model() -> set[str]:
    path = os.path.join(PACK, "spec", "generated", "FunsExternal_Template.lean")
    with open(path, "rb") as fh:
        text = fh.read().decode("utf-8")
    return {re.sub(r"\s+", " ", m).replace("@", "") for m in re.findall(r'@\[rust_fun\s+"([^"]+)"\]\s*axiom\b', text)}


def report(llbc: bytes) -> str:
    data = json.loads(llbc.decode("utf-8"))
    crate = data["translated"]
    if crate["crate_name"] != CRATE:
        raise Unexpected("crate %s" % crate["crate_name"])
    names = Names(crate)
    foreign = {i: names.path(f) for i, f in names.funs.items() if not f["item_meta"]["is_local"]}
    if len(set(foreign.values())) != len(foreign):
        raise Unexpected("two functions with one name")
    direct: set[int] = set()
    for f in names.funs.values():
        if f["item_meta"]["is_local"]:
            callees(f["body"], direct)
    direct &= set(foreign)
    axioms = without_model()
    if not axioms <= {foreign[i] for i in direct}:
        raise Unexpected("a function of the template is not called: %r" % sorted(axioms - {foreign[i] for i in direct}))
    lines = [
        "The core and alloc functions behind the extracted code, from the .llbc with SHA-256",
        hashlib.sha256(llbc).hexdigest(),
        "written by scripts/external_calls.py (its header says what is counted).",
        "",
        "called directly by a function of the crate: %d; without a model in the Aeneas library (*): %d" % (len(direct), len(axioms)),
        "declared by Charon in all: %d; without a model: %d" % (len(foreign), len(axioms)),
        "",
        "## Called directly",
    ]
    lines += ["%s %s" % ("*" if n in axioms else " ", n) for n in sorted(foreign[i] for i in direct)]
    lines += ["", "## Declared, not called directly"]
    lines += ["  " + n for n in sorted(foreign[i] for i in set(foreign) - direct)]
    return "\n".join(lines) + "\n"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="list the core and alloc functions behind the extracted code")
    ap.add_argument("llbc")
    ap.add_argument("--check", action="store_true", help="compare the list with evidence/external_calls.txt")
    args = ap.parse_args(argv)
    with open(args.llbc, "rb") as fh:
        llbc = fh.read()
    with open(os.path.join(PACK, "spec", "extract.lock"), "rb") as fh:
        want = json.loads(fh.read().decode("utf-8"))["outputs"]["llbc"]["sha256"]
    if hashlib.sha256(llbc).hexdigest() != want:
        print("external-calls: FAIL: this is not the .llbc of spec/extract.lock", file=sys.stderr)
        return 1
    try:
        text = report(llbc)
    except Unexpected as exc:
        print("external-calls: FAIL: cannot read the .llbc: %s" % exc, file=sys.stderr)
        return 1
    if not args.check:
        sys.stdout.buffer.write(text.encode("utf-8"))
        return 0
    with open(os.path.join(PACK, "evidence", "external_calls.txt"), "rb") as fh:
        if fh.read() != text.encode("utf-8"):
            print("external-calls: FAIL: evidence/external_calls.txt is not what the .llbc gives", file=sys.stderr)
            return 1
    print("external-calls: PASS (%s)" % "; ".join(text.split("\n")[4:6]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
