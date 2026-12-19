# An infinite invariant filtration on the countable atomless Boolean algebra

A negative answer to Yang–Bojańczyk–Klin’s [LICS 2026 question in §9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.82/LIPIcs.LICS.2026.82.html#S9)
on finite length in characteristic zero. On the free module with one basis
vector for each clopen set of Cantor space, disjoint products of differences
generate a strictly descending chain of subspaces invariant under every
Boolean algebra automorphism. An (n)-point test annihilates layer (n+1)
and takes the value ((-1)^n) on a chosen layer-(n) vector. This works over
any field. It does not resolve the separate ascending-chain question.

- [Exact source question](TARGET.md)
- [Paper](paper/main.pdf) and [LaTeX](paper/main.tex)
- [Adversarial review](REVIEW.md)
- [Lean source](lean/BooleanMoments.lean) and [build and axiom audit](lean/build.log)
- [Independent integer verification](verification/verify.py) and [replay log](verification/verify.log)

## Lean 4.33.1 full counterexample

The [source-complete rational counterexample](lean/native433/BooleanQ3SourceComplete.lean) additionally verifies oligomorphy of the concrete inclusion structure and the final invariant strict chain under its full automorphism group. The [native compiler and axiom audit](lean/native433/axiom-audit.log) records 33 declarations, including the full endpoint, with only standard axioms. Recheck with `LEAN_BIN="$(command -v lean)" ./lean/native433/verify.sh` using official Lean 4.33.1. This annex is independent of the existing Lean 4.36.0 Mathlib files. It is a native check, not a platform acceptance claim.

## Reproduce

```sh
python3 verification/verify.py
(cd lean && lake exe cache get)
./lean/build.sh
python3 verification/audit_build.py
(cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex &&
  pdflatex -interaction=nonstopmode -halt-on-error main.tex)
```

Lean and Mathlib are pinned in `lean/`. The build script takes the shared
sprint lock for both compilation and the axiom audit. Lean checks the
invariant strict chain on the actual Cantor clopen algebra and countability.
The paper proves oligomorphy via a prefix-matching argument. The exact
finite replay is independent of Lean and is not a substitute for the unbounded
proof.
