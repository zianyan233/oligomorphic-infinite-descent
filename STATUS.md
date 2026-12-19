STATUS: SOLVED

The answer to the characteristic-zero finite-length question in
[Yang–Bojańczyk–Klin, LICS 2026, §9, p. 82:25](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.82/LIPIcs.LICS.2026.82.pdf#page=25)
is **no**. The inclusion structure on the countable atomless Boolean
algebra is oligomorphic and its free permutation module has an infinite
strict descending chain of invariant subspaces, already over Q and in
fact over every field. This does not settle the separate ascending-chain
question.

- [TARGET.md](TARGET.md): exact published statement and overlap audit.
- [paper/main.pdf](paper/main.pdf): complete proof, including oligomorphy
  and an independent dual description of the filtration. Both PDF pages
  were rendered and inspected.
- [REVIEW.md](REVIEW.md): adversarial mathematical review.
- [lean/build.log](lean/build.log): locked Lean 4.36.0 and pinned Mathlib
  build and audit, exit 0, no errors or proof placeholders. All eight
  audited declarations depend only on propext, Classical.choice and
  Quot.sound. Lean checks countability and the invariant strict descent
  on the concrete Cantor clopen algebra; the paper proves oligomorphy.
- [verification/verify.log](verification/verify.log): exact integer
  replay and independent build-log validation, exit 0.

This repository contains the complete paper argument and the scoped Lean 4.36.0 audit described above. The audit does not formalize the oligomorphy argument.
