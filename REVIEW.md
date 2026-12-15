# Adversarial review

## Target and logical scope

- The source asks for a universal assertion about oligomorphic structures
  in characteristic zero. A single countable oligomorphic Boolean algebra
  with an infinite strict descending chain over Q disproves that assertion.
  The proof works over any field; in characteristic two the sign becomes
  1, not 0.
- Definition 4.5 is a bound on the lengths of **all** chains, not just the
  ascending chain condition. Reversing each finite prefix of the constructed
  chain gives ascending chains of arbitrarily large finite length. It does
  not give an infinite ascending chain.
- This is the free algebraic permutation module, with one independent
  basis vector for each clopen set. It is not the space of locally
  constant functions on Cantor space or a Hilbert-space completion.
  Multiplication is introduced as a device on the same vector space.
  It preserves the basis indexing and imposes no additive relations.
- The proof does not depend on altered quantifiers, a typo, or on restricting
  to one of the paper's already-settled approximation classes.

## Failure modes checked

1. **Countability and oligomorphy are distinct.** Countability follows from
   finite prefix descriptions; oligomorphy follows from labelled Boolean
   cells and the explicit prefix-replacement homeomorphism. There is no
   assumption that the Cantor space itself is countable. Cylinders may
   initially have different sizes or depths; splitting each side until the
   number of blocks agrees is sufficient.
2. **The group really acts on the generators.** Every Boolean automorphism,
   including one not presented as a prefix map, preserves disjointness,
   union and the zero element. Hence it permutes the generating set of
   every layer. For oligomorphy we only need a subgroup large enough to
   match the cells; for invariance we use the full group.
3. **Merging does not break disjointness.** Union of the first two blocks
   stays disjoint from every untouched block. Multiplication distributes
   over the two subtractions in the merge identity. The chain starts at
   degree 1: the span of the degree-0 cube alone is not its predecessor.
4. **Strictness is not dimension counting across different spaces.**
   At step n a single functional on the entire same free module vanishes
   on every degree-(n+1) generator and detects a specific degree-n
   generator. A point can hit at most one block of a disjoint family.
   The displayed witness uses distinct points, one in each nonempty
   block. Its value is exactly a unit, not just a generically nonzero value.
5. **No invariance assumption about individual point evaluations.**
   A fixed evaluation need not be G-invariant. Only its annihilation of
   the high-degree span is needed. The invariant span proof is independent.
6. **Independent kernel check.** On any finite Boolean subalgebra the
   disjoint-difference vectors give a unitriangular basis. The signed
   subset incidence matrix gives precisely the predicted vanishing
   layer; choosing one point in each finite atom realizes every test
   used in the triangular inversion. Refining the finite algebra splits
   atoms but does not change the original evaluations on their unions.

## Verification boundaries

The Lean proof models the concrete Cantor clopen algebra, checks the
invariant strict chain and its countability, and uses arbitrary fields.
The mathematical proof identifies this action as oligomorphic
by a finite cylinder matching argument. The exact integer verifier
checks the signed incidence identities and finite refinements independently;
its finite test ranges are not used to infer the unbounded result.

The source uses relational structures; the witness is the single-relation
inclusion structure on the clopens. Its order determines all Boolean
operations. Its finite induced suborders need not preserve disjointness
(an overlapping incomparable pair has the same suborder as a disjoint
incomparable pair), so it is not homogeneous in that presentation.
