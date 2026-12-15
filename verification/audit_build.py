#!/usr/bin/env python3
"""Check the successful locked Lean log against the requested axiom policy."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify():
    log = (ROOT / "lean/build.log").read_text()
    if (not log.rstrip().endswith("exit=0")
            or "Build completed successfully" not in log
            or re.search(r"(?i)\b(?:warning|error):|\bsorryAx\b", log)):
        raise SystemExit("Lean did not produce a clean successful build and audit")
    requested = set(re.findall(r"^#print axioms (\S+)",
                               (ROOT / "lean/Audit.lean").read_text(), re.M))
    found = set()
    for name, fields in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        deps = {x.strip() for x in fields.split(",") if x.strip()}
        if not deps <= ALLOWED:
            raise SystemExit(f"{name}: unexpected axioms {sorted(deps - ALLOWED)}")
        found.add(name)
    found.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
    if not requested or found != requested:
        raise SystemExit(f"Audit declarations differ: missing={requested - found}, extra={found - requested}")
    for source in (ROOT / "lean").glob("*.lean"):
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source.read_text()):
            raise SystemExit(f"Unapproved proof escape hatch in {source.name}")
    print(f"PASS: Lean build and {len(found)} axiom reports; no proof escape hatches")


if __name__ == "__main__":
    verify()
