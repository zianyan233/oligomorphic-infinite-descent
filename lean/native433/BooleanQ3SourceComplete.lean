import Init.Data.List.Nat.Pairwise
import Init.Data.Fin.Lemmas
import Init.Data.Rat
import Init.Data.Int.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases

set_option warningAsError true

/- A small Lean-native all-depth separating-cube proof; no Mathlib/Finsupp.
   This is a finite formal-sum syntax, not a declaration about Submodule.
   The exact bridge to a free vector module and the actual Boolean model
   are separate. Static, subject to pinned Lean checking. -/

namespace LICSBooleanQ3.Light

universe u v w

def prepend {n : Nat} (b : Bool) (s : Fin n → Bool) :
    Fin (n + 1) → Bool :=
  Fin.cases b s

@[simp] theorem prepend_zero {n : Nat} (b : Bool) (s : Fin n → Bool) :
    prepend b s 0 = b := by simp [prepend]

@[simp] theorem prepend_succ {n : Nat} (b : Bool) (s : Fin n → Bool)
    (i : Fin n) : prepend b s i.succ = s i := by simp [prepend]

/-- Binary subtraction of basis vectors encodes a finite formal sum. -/
inductive Formal (B : Type u) : Type u
  | basis : B → Formal B
  | sub : Formal B → Formal B → Formal B

def Formal.rename {B : Type u} {C : Type v} (g : B → C) :
    Formal B → Formal C
  | .basis b => .basis (g b)
  | .sub v w => .sub (rename g v) (rename g w)

/-- Only the sign facts needed by the combinatorial argument. Every nonzero
ring with subtraction supplies this structure, as does the integer model. -/
structure SignOps (R : Type w) where
  zero : R
  one : R
  sub : R → R → R
  sub_self : ∀ a, sub a a = zero
  sub_from_zero_nonzero : ∀ a, a ≠ zero → sub zero a ≠ zero
  one_nonzero : one ≠ zero

def SignOps.integers : SignOps Int where
  zero := 0
  one := 1
  sub := Int.sub
  sub_self := Int.sub_self
  sub_from_zero_nonzero := by
    intro a h hz
    change (0 : Int) - a = 0 at hz
    omega
  one_nonzero := by decide

def Formal.value {B : Type u} {R : Type w} (o : SignOps R) (f : B → R) :
    Formal B → R
  | .basis b => f b
  | .sub v w => o.sub (value o f v) (value o f w)

theorem Formal.value_rename {B : Type u} {C : Type v} {R : Type w}
    (o : SignOps R) (g : B → C) (f : C → R) (v : Formal B) :
    value o f (rename g v) = value o (fun b => f (g b)) v := by
  induction v with
  | basis b => rfl
  | sub v w hv hw => simp only [rename, value, hv, hw]

def alternation {B : Type u} :
    (d : Nat) → ((Fin d → Bool) → B) → Formal B
  | 0, f => .basis (f Fin.elim0)
  | d + 1, f =>
      .sub (alternation d (fun s => f (prepend false s)))
        (alternation d (fun s => f (prepend true s)))

def altValue {R : Type w} (o : SignOps R) :
    (d : Nat) → ((Fin d → Bool) → R) → R
  | 0, f => f Fin.elim0
  | d + 1, f => o.sub (altValue o d (fun s => f (prepend false s)))
      (altValue o d (fun s => f (prepend true s)))

theorem value_alternation {B : Type u} {R : Type w} (o : SignOps R)
    (e : B → R) (d : Nat) (f : (Fin d → Bool) → B) :
    (alternation d f).value o e = altValue o d (fun s => e (f s)) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [alternation, Formal.value, altValue, ih]

theorem alt_zero {R : Type w} (o : SignOps R) (d : Nat) :
    altValue o d (fun _ => o.zero) = o.zero := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [altValue, ih, o.sub_self]

theorem alt_ignore {R : Type w} (o : SignOps R) :
    ∀ (d : Nat) (f : (Fin d → Bool) → R) (i : Fin d),
      (∀ s t : Fin d → Bool, (∀ j, j ≠ i → s j = t j) → f s = f t) →
        altValue o d f = o.zero := by
  intro d
  induction d with
  | zero =>
      intro f i
      exact Fin.elim0 i
  | succ d ih =>
      intro f i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro hf
        have hfun : (fun s : Fin d → Bool => f (prepend false s)) =
            (fun s : Fin d → Bool => f (prepend true s)) := by
          funext s
          apply hf
          intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro h
            exact (h rfl).elim
          · intro _
            simp
        simp only [altValue, hfun, o.sub_self]
      · intro hf
        have hg (b : Bool) :
            altValue o d (fun s => f (prepend b s)) = o.zero := by
          apply ih _ i
          intro s t hst
          apply hf
          intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            simp
          · intro hn
            have hj : j ≠ i := fun h => hn (congrArg Fin.succ h)
            simpa only [prepend_succ] using hst j hj
        simp only [altValue, hg, o.sub_self]

private theorem allTrue_prepend {n : Nat} (s : Fin n → Bool) :
    (∀ j, prepend true s j = true) ↔ ∀ j, s j = true := by
  constructor
  · intro h j
    simpa only [prepend_succ] using h j.succ
  · intro h j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact prepend_zero _ _
    · simpa only [prepend_succ] using h i

theorem alt_allTrue_nonzero {R : Type w} (o : SignOps R) (d : Nat) :
    altValue o d (fun s => if ∀ i, s i = true then o.one else o.zero) ≠ o.zero := by
  classical
  induction d with
  | zero =>
      have h : ∀ i : Fin 0, (Fin.elim0 : Fin 0 → Bool) i = true :=
        fun i => Fin.elim0 i
      simpa only [altValue, if_pos h] using o.one_nonzero
  | succ d ih =>
      have left_eq : (fun s : Fin d → Bool =>
          if ∀ i, prepend false s i = true then o.one else o.zero) =
          (fun _ => o.zero) := by
        funext s
        apply if_neg
        intro h
        have e : false = true := by simpa only [prepend_zero] using h 0
        exact Bool.noConfusion e
      have right_eq : (fun s : Fin d → Bool =>
          if ∀ i, prepend true s i = true then o.one else o.zero) =
          (fun s => if ∀ i, s i = true then o.one else o.zero) := by
        funext s
        simp only [allTrue_prepend]
      simpa only [altValue, left_eq, right_eq, alt_zero] using
        o.sub_from_zero_nonzero _ ih

/-- Delete one distinguished value from a finite ordinal. -/
private def skipValue {m : Nat} (k a : Fin (m + 1)) (hn : a ≠ k) : Fin m := by
  have av := a.isLt
  have kv := k.isLt
  have hn' : a.val ≠ k.val := fun h => hn (Fin.ext h)
  exact if hl : a.val < k.val then
    ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩

private theorem skipValue_injective {m : Nat} (k a b : Fin (m + 1))
    (ha : a ≠ k) (hb : b ≠ k)
    (h : skipValue k a ha = skipValue k b hb) : a = b := by
  apply Fin.ext
  have haa : a.val ≠ k.val := fun e => ha (Fin.ext e)
  have hbb : b.val ≠ k.val := fun e => hb (Fin.ext e)
  have e := congrArg Fin.val h
  by_cases h₁ : a.val < k.val <;> by_cases h₂ : b.val < k.val <;>
    simp only [skipValue, h₁, h₂, dite_true, dite_false] at e <;> omega

theorem fin_inj_le :
    ∀ {n m : Nat} (f : Fin n → Fin m), (∀ ⦃i j⦄, f i = f j → i = j) → n ≤ m := by
  intro n
  induction n with
  | zero =>
      intro m f h
      exact Nat.zero_le m
  | succ n ih =>
      intro m f h
      cases m with
      | zero => exact Fin.elim0 (f 0)
      | succ m =>
          let k := f 0
          have hn (i : Fin n) : f i.succ ≠ k := by
            intro e
            exact Fin.succ_ne_zero i (h e)
          let f' : Fin n → Fin m := fun i => skipValue k (f i.succ) (hn i)
          have hi : ∀ ⦃i j⦄, f' i = f' j → i = j := by
            intro i j e
            have he := skipValue_injective k (f i.succ) (f j.succ) (hn i) (hn j) e
            exact Fin.succ_inj.mp (h he)
          exact Nat.succ_le_succ (ih f' hi)

structure Cube {B : Type u} {P : Type v} (ev : P → B → Prop) (n : Nat) where
  term : (Fin n → Bool) → B
  base : P → Prop
  cell : Fin n → P → Prop
  exclusive : ∀ p i j, cell i p → cell j p → i = j
  witness : Fin n → P
  witness_hit : ∀ i, cell i (witness i)
  witness_not_base : ∀ i, ¬ base (witness i)
  eval_term : ∀ s p, ev p (term s) ↔ base p ∨ ∃ i, s i = true ∧ cell i p

variable {B : Type u} {P : Type v} {ev : P → B → Prop}

theorem Cube.missing {m d : Nat} (c : Cube ev d) (p : Fin m → P)
    (hm : m < d) : ∃ i, ∀ j : Fin m, ¬ c.cell i (p j) := by
  classical
  apply Classical.byContradiction
  intro h
  have hall : ∀ i : Fin d, ∃ j : Fin m, c.cell i (p j) := by
    intro i
    apply Classical.byContradiction
    intro hn
    apply h
    exact ⟨i, fun j hj => hn ⟨j, hj⟩⟩
  let f : Fin d → Fin m := fun i => Classical.choose (hall i)
  have hf (i) : c.cell i (p (f i)) := Classical.choose_spec (hall i)
  have hi : ∀ ⦃i j⦄, f i = f j → i = j := by
    intro i j e
    apply c.exclusive (p (f i)) i j (hf i)
    simpa only [e] using hf j
  have e := fin_inj_le f hi
  omega

theorem Cube.at_witness {d : Nat} (c : Cube ev d) (s : Fin d → Bool)
    (i : Fin d) : ev (c.witness i) (c.term s) ↔ s i = true := by
  rw [c.eval_term]
  constructor
  · rintro (h | ⟨j, hj, hc⟩)
    · exact (c.witness_not_base i h).elim
    · have e := c.exclusive (c.witness i) j i hc (c.witness_hit i)
      simpa only [e] using hj
  · intro h
    exact Or.inr ⟨i, h, c.witness_hit i⟩

theorem Cube.ignores {d : Nat} (c : Cube ev d) {s t : Fin d → Bool}
    (i : Fin d) (p : P) (hp : ¬ c.cell i p)
    (hst : ∀ j, j ≠ i → s j = t j) :
    ev p (c.term s) ↔ ev p (c.term t) := by
  rw [c.eval_term s p, c.eval_term t p]
  constructor
  · rintro (h | ⟨j, hj, hc⟩)
    · exact Or.inl h
    · have hn : j ≠ i := fun e => hp (e ▸ hc)
      exact Or.inr ⟨j, (hst j hn).symm.trans hj, hc⟩
  · rintro (h | ⟨j, hj, hc⟩)
    · exact Or.inl h
    · have hn : j ≠ i := fun e => hp (e ▸ hc)
      exact Or.inr ⟨j, (hst j hn).trans hj, hc⟩

noncomputable def obs {R : Type w} (o : SignOps R) (ev : P → B → Prop)
    {m : Nat} (tests : Fin m → P) (a : B) : R := by
  classical
  exact if ∀ i, ev (tests i) a then o.one else o.zero

theorem cube_all_depths {R : Type w} (o : SignOps R)
    (n : Nat) (c : Cube ev (n + 1)) :
    (∀ (m : Nat), m ≤ n → ∀ p : Fin m → P,
      (alternation (n + 1) c.term).value o (obs o ev p) = o.zero) ∧
    (alternation (n + 1) c.term).value o (obs o ev c.witness) ≠ o.zero := by
  classical
  constructor
  · intro m h p
    rw [value_alternation]
    obtain ⟨i, hi⟩ := c.missing p (Nat.lt_succ_of_le h)
    apply alt_ignore o _ _ i
    intro s t hst
    have e : (∀ j, ev (p j) (c.term s)) ↔ (∀ j, ev (p j) (c.term t)) := by
      constructor
      · intro hs j
        exact (c.ignores i (p j) (hi j) hst).1 (hs j)
      · intro ht j
        exact (c.ignores i (p j) (hi j) hst).2 (ht j)
    simp only [obs, e]
  · rw [value_alternation]
    have e :
        (fun s : Fin (n + 1) → Bool => obs o ev c.witness (c.term s)) =
          (fun s => if ∀ j, s j = true then o.one else o.zero) := by
      funext s
      have hh : (∀ j, ev (c.witness j) (c.term s)) ↔ (∀ j, s j = true) := by
        constructor
        · intro hs j
          exact (c.at_witness s j).1 (hs j)
        · intro ht j
          exact (c.at_witness s j).2 (ht j)
      simp only [obs, hh]
    rw [e]
    exact alt_allTrue_nonzero o (n + 1)

end LICSBooleanQ3.Light

#print axioms LICSBooleanQ3.Light.Formal.value_rename
#print axioms LICSBooleanQ3.Light.alt_ignore
#print axioms LICSBooleanQ3.Light.alt_allTrue_nonzero
#print axioms LICSBooleanQ3.Light.fin_inj_le
#print axioms LICSBooleanQ3.Light.Cube.missing
#print axioms LICSBooleanQ3.Light.cube_all_depths


/- A realization of the free-vector space as the finite linear span of
point evaluations on its scalar-labeling functions, with the actual
closed invariant descending chain on this model. Init/Lean only.
Uncompiled static addendum; see scope note. -/

namespace LICSBooleanQ3.Light

universe u v w

/-- All ordinary nonzero fields supply these operations. The laws listed
here are exactly the ones used for closure / separation; the usual
vector-space laws on the function model are pointwise. -/
structure LinearOps (R : Type w) extends SignOps R where
  add : R → R → R
  smul : R → R → R
  add_zero_zero : add zero zero = zero
  smul_zero : ∀ a, smul a zero = zero

def LinearOps.integers : LinearOps Int where
  toSignOps := SignOps.integers
  add := Int.add
  smul := Int.mul
  add_zero_zero := rfl
  smul_zero := by
    intro a
    change a * (0 : Int) = 0
    exact Int.mul_zero a

/-- Raw finite linear expressions. Their realization below identifies
two expressions when they agree on every scalar labeling of the basis.
This is a standard model of the free vector space over a field. -/
inductive LinExpr (B : Type u) (R : Type w) : Type (max u w)
  | basis : B → LinExpr B R
  | zero : LinExpr B R
  | add : LinExpr B R → LinExpr B R → LinExpr B R
  | sub : LinExpr B R → LinExpr B R → LinExpr B R
  | smul : R → LinExpr B R → LinExpr B R

def LinExpr.eval {B : Type u} {R : Type w} (o : LinearOps R) (f : B → R) :
    LinExpr B R → R
  | .basis a => f a
  | .zero => o.zero
  | .add a b => o.add (eval o f a) (eval o f b)
  | .sub a b => o.sub (eval o f a) (eval o f b)
  | .smul a b => o.smul a (eval o f b)

def LinExpr.rename {B : Type u} {C : Type v} {R : Type w} (g : B → C) :
    LinExpr B R → LinExpr C R
  | .basis a => .basis (g a)
  | .zero => .zero
  | .add a b => .add (rename g a) (rename g b)
  | .sub a b => .sub (rename g a) (rename g b)
  | .smul a b => .smul a (rename g b)

def Formal.toLinExpr {B : Type u} {R : Type w} : Formal B → LinExpr B R
  | .basis a => .basis a
  | .sub a b => .sub (toLinExpr a) (toLinExpr b)

theorem LinExpr.eval_rename {B : Type u} {C : Type v} {R : Type w}
    (o : LinearOps R) (g : B → C) (f : C → R) (v : LinExpr B R) :
    (v.rename g).eval o f = v.eval o (fun a => f (g a)) := by
  induction v with
  | basis a => rfl
  | zero => rfl
  | add a b ha hb => simp only [rename, eval, ha, hb]
  | sub a b ha hb => simp only [rename, eval, ha, hb]
  | smul a b hb => simp only [rename, eval, hb]

theorem Formal.eval_toLinExpr {B : Type u} {R : Type w} (o : LinearOps R)
    (f : B → R) (v : Formal B) :
    (v.toLinExpr : LinExpr B R).eval o f = v.value o.toSignOps f := by
  induction v with
  | basis a => rfl
  | sub a b ha hb => simp only [Formal.toLinExpr, LinExpr.eval, Formal.value, ha, hb]

abbrev LinForm (B : Type u) (R : Type w) := (B → R) → R

def generated {B : Type u} {R : Type w} (o : LinearOps R)
    (v : LinForm B R) : Prop :=
  ∃ l : LinExpr B R, ∀ f, v f = l.eval o f

theorem generated_zero {B : Type u} {R : Type w} (o : LinearOps R) :
    generated (B := B) o (fun _ => o.zero) :=
  ⟨LinExpr.zero, fun _ => rfl⟩

theorem generated_add {B : Type u} {R : Type w} (o : LinearOps R)
    {v w : LinForm B R} (hv : generated o v) (hw : generated o w) :
    generated o (fun f => o.add (v f) (w f)) := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hw
  refine ⟨LinExpr.add a b, ?_⟩
  intro f
  change o.add (v f) (w f) = o.add (a.eval o f) (b.eval o f)
  rw [ha f, hb f]

theorem generated_sub {B : Type u} {R : Type w} (o : LinearOps R)
    {v w : LinForm B R} (hv : generated o v) (hw : generated o w) :
    generated o (fun f => o.sub (v f) (w f)) := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hw
  refine ⟨LinExpr.sub a b, ?_⟩
  intro f
  change o.sub (v f) (w f) = o.sub (a.eval o f) (b.eval o f)
  rw [ha f, hb f]

theorem generated_smul {B : Type u} {R : Type w} (o : LinearOps R)
    (a : R) {v : LinForm B R} (hv : generated o v) :
    generated o (fun f => o.smul a (v f)) := by
  obtain ⟨b, hb⟩ := hv
  exact ⟨LinExpr.smul a b, fun f => congrArg (o.smul a) (hb f)⟩

def transport {B : Type u} {C : Type v} {R : Type w}
    (g : B → C) (v : LinForm B R) : LinForm C R :=
  fun f => v (fun a => f (g a))

theorem generated_transport {B : Type u} {C : Type v} {R : Type w}
    (o : LinearOps R) (g : B → C) {v : LinForm B R} (hv : generated o v) :
    generated o (transport g v) := by
  obtain ⟨a, ha⟩ := hv
  refine ⟨a.rename g, fun f => ?_⟩
  exact (ha (fun b => f (g b))).trans (LinExpr.eval_rename o g f a).symm

variable {B : Type u} {P : Type v} {R : Type w}

/-- The finite-depth annihilators in the actual realization by coefficient
evaluations, rather than in raw formal-expression syntax. -/
def cut (o : LinearOps R) (ev : P → B → Prop) (n : Nat)
    (v : LinForm B R) : Prop :=
  generated o v ∧
    ∀ (m : Nat), m ≤ n → ∀ p : Fin m → P, v (obs o.toSignOps ev p) = o.zero

theorem cut_mono (o : LinearOps R) (ev : P → B → Prop) {m n : Nat}
    (h : m ≤ n) {v : LinForm B R} (hv : cut o ev n v) :
    cut o ev m v :=
  ⟨hv.1, fun j hj p => hv.2 j (Nat.le_trans hj h) p⟩

theorem cut_zero (o : LinearOps R) (ev : P → B → Prop) (n : Nat) :
    cut o ev n (fun _ => o.zero) :=
  ⟨generated_zero o, fun _ _ _ => rfl⟩

theorem cut_add (o : LinearOps R) (ev : P → B → Prop) (n : Nat)
    {v w : LinForm B R} (hv : cut o ev n v) (hw : cut o ev n w) :
    cut o ev n (fun f => o.add (v f) (w f)) := by
  refine ⟨generated_add o hv.1 hw.1, ?_⟩
  intro m hm p
  change o.add (v (obs o.toSignOps ev p)) (w (obs o.toSignOps ev p)) = o.zero
  rw [hv.2 m hm p, hw.2 m hm p, o.add_zero_zero]

theorem cut_sub (o : LinearOps R) (ev : P → B → Prop) (n : Nat)
    {v w : LinForm B R} (hv : cut o ev n v) (hw : cut o ev n w) :
    cut o ev n (fun f => o.sub (v f) (w f)) := by
  refine ⟨generated_sub o hv.1 hw.1, ?_⟩
  intro m hm p
  change o.sub (v (obs o.toSignOps ev p)) (w (obs o.toSignOps ev p)) = o.zero
  rw [hv.2 m hm p, hw.2 m hm p, o.sub_self]

theorem cut_smul (o : LinearOps R) (ev : P → B → Prop) (n : Nat)
    (a : R) {v : LinForm B R} (hv : cut o ev n v) :
    cut o ev n (fun f => o.smul a (v f)) := by
  refine ⟨generated_smul o a hv.1, ?_⟩
  intro m hm p
  change o.smul a (v (obs o.toSignOps ev p)) = o.zero
  rw [hv.2 m hm p, o.smul_zero]

/-- Pull the test points back along a source automorphism. No topology and
no Stone algebra completeness are needed. Only the inverse action on the
point test functions is used in this lemma. -/
theorem cut_transport (o : LinearOps R) (ev : P → B → Prop) (n : Nat)
    (g : B → B) (pullPoint : P → P)
    (h : ∀ p a, ev p (g a) ↔ ev (pullPoint p) a)
    {v : LinForm B R} (hv : cut o ev n v) :
    cut o ev n (transport g v) := by
  classical
  refine ⟨generated_transport o g hv.1, ?_⟩
  intro m hm p
  have e : (fun a => obs o.toSignOps ev p (g a)) =
      obs o.toSignOps ev (fun i => pullPoint (p i)) := by
    funext a
    have hiff : (∀ i, ev (p i) (g a)) ↔ ∀ i, ev (pullPoint (p i)) a := by
      constructor
      · intro hf i
        exact (h (p i) a).1 (hf i)
      · intro hf i
        exact (h (p i) a).2 (hf i)
    simp only [obs, hiff]
  change v (fun a => obs o.toSignOps ev p (g a)) = o.zero
  rw [e]
  exact hv.2 m hm (fun i => pullPoint (p i))

theorem cut_strict (o : LinearOps R) (ev : P → B → Prop) (n : Nat)
    (c : Cube ev (n + 1)) :
    ∃ v : LinForm B R, cut o ev n v ∧ ¬ cut o ev (n + 1) v := by
  let l : LinExpr B R := (alternation (n + 1) c.term).toLinExpr
  let v : LinForm B R := fun f => l.eval o f
  have h := cube_all_depths o.toSignOps n c
  refine ⟨v, ⟨⟨l, fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro m hm p
    change ((alternation (n + 1) c.term).toLinExpr : LinExpr B R).eval o
      (obs o.toSignOps ev p) = o.zero
    rw [Formal.eval_toLinExpr]
    exact h.1 m hm p
  · intro hz
    have e := hz.2 (n + 1) (Nat.le_refl _) c.witness
    change ((alternation (n + 1) c.term).toLinExpr : LinExpr B R).eval o
      (obs o.toSignOps ev c.witness) = o.zero at e
    rw [Formal.eval_toLinExpr] at e
    exact h.2 e

theorem cut_strict_all (o : LinearOps R) (ev : P → B → Prop)
    (c : ∀ n, Cube ev (n + 1)) :
    ∀ n, ∃ v : LinForm B R, cut o ev n v ∧ ¬ cut o ev (n + 1) v :=
  fun n => cut_strict o ev n (c n)

end LICSBooleanQ3.Light


/- Dyadic finite-prefix Boolean predicate algebra, Init/Lean-only.
Full Boolean automorphisms are bijections preserving ∪, ∩, ⊥ and ⊤;
complement is determined by them. Characters are maps to truth values
preserving those operations, with precomposition as the dual action.
No topology or Stone extension is needed for the invariant chain.
This static module does not yet formalize oligomorphy. -/

namespace LICSBooleanQ3.Light.Cantor

universe w

abbrev Point := Nat → Bool

def EqPrefix (n : Nat) (x y : Point) : Prop :=
  ∀ i : Nat, i < n → x i = y i

def FinitePrefix (A : Point → Prop) : Prop :=
  ∃ n : Nat, ∀ x y, EqPrefix n x y → (A x ↔ A y)

abbrev Algebra := {A : Point → Prop // FinitePrefix A}

def bot : Algebra :=
  ⟨fun _ => False, ⟨0, fun _ _ _ => Iff.rfl⟩⟩

def top : Algebra :=
  ⟨fun _ => True, ⟨0, fun _ _ _ => Iff.rfl⟩⟩

def cup (A B : Algebra) : Algebra :=
  ⟨fun x => A.1 x ∨ B.1 x, by
    obtain ⟨m, hm⟩ := A.2
    obtain ⟨n, hn⟩ := B.2
    refine ⟨max m n, ?_⟩
    intro x y h
    exact or_congr (hm x y (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (hn x y (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))⟩

def cap (A B : Algebra) : Algebra :=
  ⟨fun x => A.1 x ∧ B.1 x, by
    obtain ⟨m, hm⟩ := A.2
    obtain ⟨n, hn⟩ := B.2
    refine ⟨max m n, ?_⟩
    intro x y h
    exact and_congr (hm x y (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (hn x y (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))⟩

def compl (A : Algebra) : Algebra :=
  ⟨fun x => ¬ A.1 x, by
    obtain ⟨n, hn⟩ := A.2
    exact ⟨n, fun x y h => not_congr (hn x y h)⟩⟩

theorem Algebra.ext_pred (A B : Algebra) (h : ∀ x, A.1 x ↔ B.1 x) :
    A = B := Subtype.ext (funext (fun x => propext (h x)))

abbrev Proper := {A : Algebra // A ≠ bot ∧ A ≠ top}

structure Char where
  mem : Algebra → Prop
  mem_bot_false : ¬ mem bot
  mem_top : mem top
  mem_cup : ∀ A B, mem (cup A B) ↔ mem A ∨ mem B
  mem_cap : ∀ A B, mem (cap A B) ↔ mem A ∧ mem B

def pointChar (x : Point) : Char where
  mem A := A.1 x
  mem_bot_false := fun h => h
  mem_top := trivial
  mem_cup := fun _ _ => Iff.rfl
  mem_cap := fun _ _ => Iff.rfl

def eval (p : Char) (A : Proper) : Prop := p.mem A.1

structure Auto where
  forward : Algebra → Algebra
  backward : Algebra → Algebra
  left_inv : ∀ A, backward (forward A) = A
  right_inv : ∀ A, forward (backward A) = A
  map_bot : forward bot = bot
  map_top : forward top = top
  map_cup : ∀ A B, forward (cup A B) = cup (forward A) (forward B)
  map_cap : ∀ A B, forward (cap A B) = cap (forward A) (forward B)

theorem Auto.inj (g : Auto) {A B : Algebra} (h : g.forward A = g.forward B) :
    A = B := (g.left_inv A).symm.trans ((congrArg g.backward h).trans (g.left_inv B))

def Auto.inverse (g : Auto) : Auto where
  forward := g.backward
  backward := g.forward
  left_inv := g.right_inv
  right_inv := g.left_inv
  map_bot := g.inj (by rw [g.right_inv, g.map_bot])
  map_top := g.inj (by rw [g.right_inv, g.map_top])
  map_cup A B := g.inj (by simp only [g.right_inv, g.map_cup])
  map_cap A B := g.inj (by simp only [g.right_inv, g.map_cap])

def Auto.pullChar (g : Auto) (p : Char) : Char where
  mem A := p.mem (g.forward A)
  mem_bot_false := by rw [g.map_bot]; exact p.mem_bot_false
  mem_top := by rw [g.map_top]; exact p.mem_top
  mem_cup := by intro A B; rw [g.map_cup, p.mem_cup]
  mem_cap := by intro A B; rw [g.map_cap, p.mem_cap]

def Auto.moveProper (g : Auto) (A : Proper) : Proper :=
  ⟨g.forward A.1, fun h => A.2.1 (g.inj (h.trans g.map_bot.symm)),
    fun h => A.2.2 (g.inj (h.trans g.map_top.symm))⟩

theorem Auto.eval_transport (g : Auto) (p : Char) (A : Proper) :
    eval p (g.moveProper A) ↔ eval (g.pullChar p) A := Iff.rfl

def firstCell (k : Nat) : Algebra :=
  ⟨(fun x => x k = true ∧ ∀ j : Nat, j < k → x j = false), by
    refine ⟨k + 1, ?_⟩
    intro x y h
    have hk := h k (Nat.lt_succ_self k)
    change (x k = true ∧ ∀ j : Nat, j < k → x j = false) ↔
      (y k = true ∧ ∀ j : Nat, j < k → y j = false)
    constructor
    · rintro ⟨hx, hh⟩
      refine ⟨hk.symm.trans hx, ?_⟩
      intro j hj
      exact (h j (Nat.lt_trans hj (Nat.lt_succ_self k))).symm.trans (hh j hj)
    · rintro ⟨hy, hh⟩
      refine ⟨hk.trans hy, ?_⟩
      intro j hj
      exact (h j (Nat.lt_trans hj (Nat.lt_succ_self k))).trans (hh j hj)⟩

theorem firstCell_cap_of_ne {k l : Nat} (h : k ≠ l) :
    cap (firstCell k) (firstCell l) = bot := by
  apply Algebra.ext_pred
  intro x
  change ((x k = true ∧ ∀ j : Nat, j < k → x j = false) ∧
      (x l = true ∧ ∀ j : Nat, j < l → x j = false)) ↔ False
  constructor
  · rintro ⟨hk, hl⟩
    have hlt : k < l ∨ l < k := by omega
    rcases hlt with e | e
    · have he : x k = false := hl.2 k e
      exact Bool.noConfusion (hk.1.symm.trans he)
    · have he : x l = false := hk.2 l e
      exact Bool.noConfusion (hl.1.symm.trans he)
  · exact False.elim

def oneHot (k : Nat) : Point := fun j => decide (j = k)

theorem firstCell_hit (k : Nat) : (pointChar (oneHot k)).mem (firstCell k) := by
  change oneHot k k = true ∧ ∀ j : Nat, j < k → oneHot k j = false
  constructor
  · simp [oneHot]
  · intro j h
    have hn : j ≠ k := by omega
    simp [oneHot, hn]

theorem firstCell_origin_miss (k : Nat) :
    ¬ (pointChar (fun _ => false)).mem (firstCell k) := by
  intro h
  change false = true ∧ ∀ j : Nat, j < k → false = false at h
  exact Bool.noConfusion h.1

theorem oneHot_succ_misses_base (k : Nat) :
    ¬ (pointChar (oneHot (k + 1))).mem (firstCell 0) := by
  intro h
  change oneHot (k + 1) 0 = true ∧ ∀ j : Nat, j < 0 → oneHot (k + 1) j = false at h
  have hz : (0 : Nat) ≠ k + 1 := by omega
  simpa [oneHot, hz] using h.1

def picks :
    (m : Nat) → (Fin m → Algebra) → (Fin m → Bool) → Algebra
  | 0, _, _ => bot
  | m + 1, C, b =>
      let tail := picks m (fun i => C i.succ) (fun i => b i.succ)
      if b 0 = true then cup (C 0) tail else tail

private theorem exists_fin_succ_iff {m : Nat} {p : Fin (m + 1) → Prop} :
    (∃ i, p i) ↔ p 0 ∨ ∃ i : Fin m, p i.succ := by
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
  · rintro (h | ⟨j, h⟩)
    · exact ⟨0, h⟩
    · exact ⟨j.succ, h⟩

theorem Char.mem_picks (p : Char) :
    ∀ (m : Nat) (C : Fin m → Algebra) (s : Fin m → Bool),
      p.mem (picks m C s) ↔ ∃ i, s i = true ∧ p.mem (C i) := by
  intro m
  induction m with
  | zero =>
      intro C s
      constructor
      · intro h
        exact (p.mem_bot_false h).elim
      · rintro ⟨i, _⟩
        exact Fin.elim0 i
  | succ m ih =>
      intro C s
      rw [exists_fin_succ_iff]
      by_cases h : s 0 = true
      · rw [picks, if_pos h, p.mem_cup, ih]
        constructor
        · rintro (h0 | hr)
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr hr
        · rintro (⟨_, h0⟩ | hr)
          · exact Or.inl h0
          · exact Or.inr hr
      · rw [picks, if_neg h, ih]
        constructor
        · exact Or.inr
        · rintro (h0 | hr)
          · exact (h h0.1).elim
          · exact hr

def termData (n : Nat) (s : Fin (n + 1) → Bool) : Algebra :=
  cup (firstCell 0) (picks (n + 1) (fun i => firstCell (i.val + 1)) s)

theorem term_ne_bot (n : Nat) (s : Fin (n + 1) → Bool) :
    termData n s ≠ bot := by
  intro e
  let p := pointChar (oneHot 0)
  have h : p.mem (termData n s) := (p.mem_cup _ _).2 (Or.inl (firstCell_hit 0))
  rw [e] at h
  exact p.mem_bot_false h

theorem term_ne_top (n : Nat) (s : Fin (n + 1) → Bool) :
    termData n s ≠ top := by
  intro e
  let p := pointChar (fun _ => false)
  have h : p.mem (termData n s) := by rw [e]; exact p.mem_top
  rcases (p.mem_cup _ _).1 h with hbase | hrest
  · exact firstCell_origin_miss 0 hbase
  · obtain ⟨i, _, hi⟩ := (p.mem_picks _ _ _).1 hrest
    exact firstCell_origin_miss (i.val + 1) hi

def termProper (n : Nat) (s : Fin (n + 1) → Bool) : Proper :=
  ⟨termData n s, term_ne_bot n s, term_ne_top n s⟩

theorem eval_termProper (p : Char) (n : Nat) (s : Fin (n + 1) → Bool) :
    eval p (termProper n s) ↔
      p.mem (firstCell 0) ∨ ∃ i, s i = true ∧ p.mem (firstCell (i.val + 1)) := by
  exact (p.mem_cup _ _).trans (or_congr Iff.rfl (p.mem_picks _ _ _))

def explicitCube (n : Nat) : Cube eval (n + 1) where
  term := termProper n
  base p := p.mem (firstCell 0)
  cell i p := p.mem (firstCell (i.val + 1))
  exclusive := by
    intro p i j hi hj
    apply Classical.byContradiction
    intro h
    have e : i.val + 1 ≠ j.val + 1 := by
      intro e
      exact h (Fin.ext (Nat.succ.inj e))
    have hm := (p.mem_cap _ _).2 ⟨hi, hj⟩
    rw [firstCell_cap_of_ne e] at hm
    exact p.mem_bot_false hm
  witness i := pointChar (oneHot (i.val + 1))
  witness_hit i := firstCell_hit (i.val + 1)
  witness_not_base i := oneHot_succ_misses_base i.val
  eval_term s p := eval_termProper p n s

def fromCode (n : Nat) (f : (Fin n → Bool) → Bool) : Algebra :=
  ⟨(fun x => f (fun i => x i.val) = true), by
    refine ⟨n, ?_⟩
    intro x y h
    have e : (fun i : Fin n => x i.val) = (fun i : Fin n => y i.val) := by
      funext i
      exact h i.val i.isLt
    change f (fun i : Fin n => x i.val) = true ↔ f (fun i : Fin n => y i.val) = true
    rw [e]⟩

theorem every_clopen_has_code (A : Algebra) :
    ∃ (n : Nat) (f : (Fin n → Bool) → Bool), fromCode n f = A := by
  classical
  obtain ⟨n, hn⟩ := A.2
  let ext (s : Fin n → Bool) (i : Nat) : Bool :=
    if hi : i < n then s ⟨i, hi⟩ else false
  let f : (Fin n → Bool) → Bool := fun s => decide (A.1 (ext s))
  refine ⟨n, f, ?_⟩
  apply Algebra.ext_pred _ _
  intro x
  change decide (A.1 (ext (fun i : Fin n => x i.val))) = true ↔ A.1 x
  rw [decide_eq_true_eq]
  apply hn
  intro i hi
  simp [ext, hi]


def bitSet (n : Nat) (b : Bool) : Algebra :=
  ⟨fun x => x n = b, by
    refine ⟨n + 1, ?_⟩
    intro x y h
    have hxy := h n (Nat.lt_succ_self n)
    change x n = b ↔ y n = b
    rw [hxy]⟩

/-- Every nonempty member of this algebra has a decomposition into two
disjoint nonempty members of the algebra. -/
theorem atomless_split (A : Algebra) (hx : ∃ x, A.1 x) :
    ∃ U V : Algebra, cup U V = A ∧ cap U V = bot ∧
      (∃ x, U.1 x) ∧ (∃ x, V.1 x) := by
  classical
  obtain ⟨x, hx⟩ := hx
  obtain ⟨n, hn⟩ := A.2
  let U := cap A (bitSet n true)
  let V := cap A (bitSet n false)
  let changeBit (b : Bool) : Point := fun i => if i = n then b else x i
  have hp (b : Bool) : EqPrefix n x (changeBit b) := by
    intro i hi
    have e : i ≠ n := by omega
    simp only [changeBit, if_neg e]
  have hy (b : Bool) : A.1 (changeBit b) := (hn x (changeBit b) (hp b)).1 hx
  have hybit (b : Bool) : changeBit b n = b := by simp [changeBit]
  refine ⟨U, V, ?_, ?_, ⟨changeBit true, hy true, hybit true⟩,
    ⟨changeBit false, hy false, hybit false⟩⟩
  · apply Algebra.ext_pred
    intro y
    change (A.1 y ∧ y n = true) ∨ (A.1 y ∧ y n = false) ↔ A.1 y
    cases h : y n <;> simp
  · apply Algebra.ext_pred
    intro y
    change ((A.1 y ∧ y n = true) ∧ (A.1 y ∧ y n = false)) ↔ False
    constructor
    · rintro ⟨⟨_, ht⟩, ⟨_, hf⟩⟩
      exact Bool.noConfusion (ht.symm.trans hf)
    · exact False.elim

/-- Pure Init version: strictness and all Boolean automorphism invariance
on the finite-linear-span model of the free module. The pointwise
add/sub/scalar closure is supplied by the earlier generic cut lemmas. -/
theorem dyadic_chain {R : Type w} (o : LinearOps R) :
    (∀ n, ∃ v : LinForm Proper R, cut o eval n v ∧ ¬ cut o eval (n + 1) v) ∧
    (∀ (g : Auto) (n : Nat) (v : LinForm Proper R),
      cut o eval n v → cut o eval n (transport g.moveProper v)) := by
  constructor
  · exact cut_strict_all o eval explicitCube
  · intro g n v h
    exact cut_transport o eval n g.moveProper g.pullChar g.eval_transport h

end LICSBooleanQ3.Light.Cantor

#print axioms LICSBooleanQ3.Light.Formal.eval_toLinExpr
#print axioms LICSBooleanQ3.Light.cut_zero
#print axioms LICSBooleanQ3.Light.cut_add
#print axioms LICSBooleanQ3.Light.cut_sub
#print axioms LICSBooleanQ3.Light.cut_smul
#print axioms LICSBooleanQ3.Light.cut_transport
#print axioms LICSBooleanQ3.Light.cut_strict_all
#print axioms LICSBooleanQ3.Light.Cantor.explicitCube
#print axioms LICSBooleanQ3.Light.Cantor.every_clopen_has_code
#print axioms LICSBooleanQ3.Light.Cantor.atomless_split
#print axioms LICSBooleanQ3.Light.Cantor.dyadic_chain

/-
Static extension of the exact accepted BooleanEvaluationConcreteCombined-R2.lean.
Combine by inserting import Init.Data.Rat at its header and appending this
namespace. No Mathlib is needed. This file is not a standalone Lean module.
-/

namespace LICSBooleanQ3.Light.NativeRat

universe u

def signs : SignOps Rat where
  zero := 0
  one := 1
  sub := Rat.sub
  sub_self := fun _ => Rat.sub_self
  sub_from_zero_nonzero := by
    intro a ha e
    change (0 : Rat) - a = 0 at e
    have h := Rat.sub_add_cancel (a := (0 : Rat)) (b := a)
    rw [e, Rat.zero_add] at h
    exact ha h
  one_nonzero := by decide

def ops : LinearOps Rat where
  toSignOps := signs
  add := Rat.add
  smul := Rat.mul
  add_zero_zero := Rat.zero_add 0
  smul_zero := Rat.mul_zero

/-- The native exact rational implementation has no finite characteristic. -/
theorem natCast_injective (m n : Nat) (h : (m : Rat) = (n : Rat)) : m = n :=
  Rat.natCast_inj.mp h

variable {B : Type u}

noncomputable def delta (a : B) : B → Rat := by
  classical
  exact fun x => if x = a then 1 else 0

noncomputable def mask (a : B) (c : B → Rat) : B → Rat := by
  classical
  exact fun x => if x = a then 0 else c x

noncomputable def coeff (v : LinForm B Rat) : B → Rat := fun a => v (delta a)

def Supported (c : B → Rat) : Prop := ∃ s : List B, ∀ a, a ∉ s → c a = 0

abbrev Coefficients (B : Type u) := {c : B → Rat // Supported c}
abbrev Expressions (B : Type u) := {v : LinForm B Rat // generated ops v}

/-- Order-independent on every supported coefficient function. Masking the
current coordinate is what makes the sum work even on a repeated list. -/
noncomputable def evalList : List B → (B → Rat) → LinForm B Rat
  | [], _ => fun _ => 0
  | a :: s, c => fun f => c a * f a + evalList s (mask a c) f

theorem evalList_delta (s : List B) (c : B → Rat) (x : B) :
    evalList s c (delta x) = @ite Rat (x ∈ s) (Classical.propDecidable _) (c x) 0 := by
  classical
  induction s generalizing c with
  | nil => simp [evalList]
  | cons a s ih =>
      by_cases e : x = a
      · subst x
        change c a * delta a a + evalList s (mask a c) (delta a) = _
        rw [ih]
        simp [delta, mask, Rat.add_zero]
      · change c a * delta x a + evalList s (mask a c) (delta x) = _
        rw [ih]
        simp [delta, mask, e, Ne.symm e, Rat.zero_add]

theorem evalList_generated (s : List B) (c : B → Rat) :
    generated ops (evalList s c) := by
  induction s generalizing c with
  | nil => exact generated_zero ops
  | cons a s ih =>
      have ha : generated ops (fun f : B → Rat => f a) :=
        ⟨LinExpr.basis a, fun _ => rfl⟩
      exact generated_add ops (generated_smul ops (c a) ha) (ih (mask a c))

private theorem delta_symm (a b : B) : delta a b = delta b a := by
  classical
  by_cases h : a = b
  · subst b
    rfl
  · simp [delta, h, Ne.symm h]

private theorem regroup (a b c d : Rat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := Rat.add_assoc _ _ _
    _ = a + (c + (b + d)) := congrArg (fun t => a + t) (Rat.add_left_comm _ _ _)
    _ = (a + c) + (b + d) := (Rat.add_assoc _ _ _).symm

private theorem regroup_sub (a b c d : Rat) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, regroup a b (-c) (-d)]
  simp only [Rat.sub_eq_add_neg]

private theorem mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

structure Linear (v : LinForm B Rat) : Prop where
  zero : v (fun _ => 0) = 0
  add : ∀ f g, v (fun x => f x + g x) = v f + v g
  smul : ∀ a f, v (fun x => a * f x) = a * v f

private theorem expr_linear (e : LinExpr B Rat) :
    Linear (fun f => e.eval ops f) := by
  induction e with
  | basis a => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | zero =>
      exact ⟨rfl, fun _ _ => (Rat.zero_add 0).symm, fun a _ => (Rat.mul_zero a).symm⟩
  | add a b ha hb =>
      refine ⟨?_, ?_, ?_⟩
      · change a.eval ops (fun _ => 0) + b.eval ops (fun _ => 0) = 0
        rw [ha.zero, hb.zero, Rat.zero_add]
      · intro f g
        change a.eval ops (fun x => f x + g x) + b.eval ops (fun x => f x + g x) =
          (a.eval ops f + b.eval ops f) + (a.eval ops g + b.eval ops g)
        rw [ha.add f g, hb.add f g]
        exact regroup _ _ _ _
      · intro c f
        change a.eval ops (fun x => c * f x) + b.eval ops (fun x => c * f x) =
          c * (a.eval ops f + b.eval ops f)
        rw [ha.smul c f, hb.smul c f]
        exact (Rat.mul_add _ _ _).symm
  | sub a b ha hb =>
      refine ⟨?_, ?_, ?_⟩
      · change a.eval ops (fun _ => 0) - b.eval ops (fun _ => 0) = 0
        rw [ha.zero, hb.zero, Rat.sub_self]
      · intro f g
        change a.eval ops (fun x => f x + g x) - b.eval ops (fun x => f x + g x) =
          (a.eval ops f - b.eval ops f) + (a.eval ops g - b.eval ops g)
        rw [ha.add f g, hb.add f g]
        exact regroup_sub _ _ _ _
      · intro c f
        change a.eval ops (fun x => c * f x) - b.eval ops (fun x => c * f x) =
          c * (a.eval ops f - b.eval ops f)
        rw [ha.smul c f, hb.smul c f]
        exact (mul_sub _ _ _).symm
  | smul a e he =>
      refine ⟨?_, ?_, ?_⟩
      · change a * e.eval ops (fun _ => 0) = 0
        rw [he.zero, Rat.mul_zero]
      · intro f g
        change a * e.eval ops (fun x => f x + g x) =
          a * e.eval ops f + a * e.eval ops g
        rw [he.add f g]
        exact Rat.mul_add _ _ _
      · intro c f
        change a * e.eval ops (fun x => c * f x) = c * (a * e.eval ops f)
        rw [he.smul c f, ← Rat.mul_assoc, Rat.mul_comm a c, Rat.mul_assoc]

theorem generated_linear {v : LinForm B Rat} (hv : generated ops v) : Linear v := by
  obtain ⟨e, he⟩ := hv
  have h : v = fun f => e.eval ops f := funext he
  rw [h]
  exact expr_linear e

private def labels : LinExpr B Rat → List B
  | .basis a => [a]
  | .zero => []
  | .add a b | .sub a b => labels a ++ labels b
  | .smul _ a => labels a

private theorem expr_agrees (e : LinExpr B Rat) {f g : B → Rat}
    (h : ∀ x, x ∈ labels e → f x = g x) : e.eval ops f = e.eval ops g := by
  induction e with
  | basis a => exact h a (by simp [labels])
  | zero => rfl
  | add a b ha hb =>
      change a.eval ops f + b.eval ops f = a.eval ops g + b.eval ops g
      rw [ha (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          hb (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | sub a b ha hb =>
      change a.eval ops f - b.eval ops f = a.eval ops g - b.eval ops g
      rw [ha (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          hb (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | smul a e he =>
      change a * e.eval ops f = a * e.eval ops g
      rw [he (fun x hx => h x hx)]

theorem generated_depends {v : LinForm B Rat} (hv : generated ops v) :
    ∃ l : List B, ∀ f g : B → Rat, (∀ a, a ∈ l → f a = g a) → v f = v g := by
  obtain ⟨e, he⟩ := hv
  exact ⟨labels e, fun f g h => (he f).trans ((expr_agrees e h).trans (he g).symm)⟩

theorem coefficient_supported {v : LinForm B Rat} (hv : generated ops v) :
    Supported (coeff v) := by
  classical
  obtain ⟨s, hcontrol⟩ := generated_depends hv
  refine ⟨s, fun x hx => ?_⟩
  change v (delta x) = 0
  apply (hcontrol (delta x) (fun _ => 0) ?_).trans (generated_linear hv).zero
  intro y hy
  have hxy : y ≠ x := fun e => hx (e ▸ hy)
  simp [delta, hxy]

theorem interpolate_invariant {v : LinForm B Rat} (hv : Linear v)
    (l : List B) (f : B → Rat) :
    v (fun x => evalList l f (delta x)) = evalList l f (coeff v) := by
  induction l generalizing f with
  | nil => exact hv.zero
  | cons a l ih =>
      change v (fun x => f a * delta x a + evalList l (mask a f) (delta x)) =
        f a * v (delta a) + evalList l (mask a f) (coeff v)
      have e : (fun x => delta x a) = delta a := funext fun x => delta_symm x a
      rw [hv.add, hv.smul, e, ih]

theorem coefficient_injective {v w : LinForm B Rat}
    (hv : generated ops v) (hw : generated ops w) (e : coeff v = coeff w) : v = w := by
  classical
  obtain ⟨a, ha⟩ := generated_depends hv
  obtain ⟨b, hb⟩ := generated_depends hw
  let l := a ++ b
  funext f
  have hf (x : B) (hx : x ∈ l) : f x = evalList l f (delta x) := by
    rw [evalList_delta, if_pos hx]
  calc
    v f = v (fun x => evalList l f (delta x)) :=
      ha _ _ (fun x hx => hf x (List.mem_append.mpr (Or.inl hx)))
    _ = evalList l f (coeff v) := interpolate_invariant (generated_linear hv) _ _
    _ = evalList l f (coeff w) := by rw [e]
    _ = w (fun x => evalList l f (delta x)) :=
      (interpolate_invariant (generated_linear hw) _ _).symm
    _ = w f := (hb _ _ (fun x hx => hf x (List.mem_append.mpr (Or.inr hx)))).symm

/-- Delta-label evaluation identifies the finite-linear-span model with the
explicit subtype of finitely supported coefficient functions. -/
noncomputable def toCoefficients (v : Expressions B) : Coefficients B :=
  ⟨coeff v.1, coefficient_supported v.2⟩

noncomputable def fromCoefficients (c : Coefficients B) : Expressions B :=
  ⟨evalList (Classical.choose c.2) c.1, evalList_generated _ _⟩

theorem to_from (c : Coefficients B) : toCoefficients (fromCoefficients c) = c := by
  classical
  apply Subtype.ext
  funext x
  change evalList (Classical.choose c.2) c.1 (delta x) = c.1 x
  rw [evalList_delta]
  by_cases h : x ∈ Classical.choose c.2
  · rw [if_pos h]
  · rw [if_neg h, Classical.choose_spec c.2 x h]

theorem from_to (v : Expressions B) : fromCoefficients (toCoefficients v) = v := by
  apply Subtype.ext
  apply coefficient_injective (fromCoefficients (toCoefficients v)).2 v.2
  exact congrArg Subtype.val (to_from (toCoefficients v))

private theorem coefficient_transport {C : Type u}
    (forward : B → C) (backward : C → B)
    (hc : ∀ y, forward (backward y) = y) (hb : ∀ x, backward (forward x) = x)
    (v : LinForm B Rat) (y : C) :
    coeff (transport forward v) y = coeff v (backward y) := by
  classical
  have e : (fun x => delta y (forward x)) = delta (backward y) := by
    funext x
    have hiff : forward x = y ↔ x = backward y :=
      ⟨fun h => (hb x).symm.trans (congrArg backward h), fun h => (congrArg forward h).trans (hc y)⟩
    simp [delta, hiff]
  exact congrArg v e

open Cantor

/-- A cutoff on rational finite-support vectors, directly on the exact
coefficient functions, so closure and equivariance cannot depend on a
chosen expression representative. -/
def qcut (n : Nat) (c : Proper → Rat) : Prop :=
  ∃ v : LinForm Proper Rat, cut ops eval n v ∧ coeff v = c

theorem qcut_supported {n : Nat} {c : Proper → Rat} (h : qcut n c) : Supported c := by
  obtain ⟨v, hv, rfl⟩ := h
  exact coefficient_supported hv.1

theorem qcut_mono {c : Proper → Rat} {m n : Nat} (h : m ≤ n)
    (hc : qcut n c) : qcut m c := by
  obtain ⟨v, hv, e⟩ := hc
  exact ⟨v, cut_mono ops eval h hv, e⟩

theorem qcut_zero (n : Nat) : qcut n (fun _ => 0) :=
  ⟨fun _ => 0, cut_zero ops eval n, rfl⟩

theorem qcut_add {n : Nat} {c d : Proper → Rat} (hc : qcut n c) (hd : qcut n d) :
    qcut n (fun x => c x + d x) := by
  obtain ⟨v, hv, rfl⟩ := hc
  obtain ⟨w, hw, rfl⟩ := hd
  exact ⟨fun f => v f + w f, cut_add ops eval n hv hw, rfl⟩

theorem qcut_sub {n : Nat} {c d : Proper → Rat} (hc : qcut n c) (hd : qcut n d) :
    qcut n (fun x => c x - d x) := by
  obtain ⟨v, hv, rfl⟩ := hc
  obtain ⟨w, hw, rfl⟩ := hd
  exact ⟨fun f => v f - w f, cut_sub ops eval n hv hw, rfl⟩

theorem qcut_smul {n : Nat} {c : Proper → Rat} (a : Rat) (hc : qcut n c) :
    qcut n (fun x => a * c x) := by
  obtain ⟨v, hv, rfl⟩ := hc
  exact ⟨fun f => a * v f, cut_smul ops eval n a hv, rfl⟩

theorem qcut_automorphism {n : Nat} (g : Auto) {c : Proper → Rat} (hc : qcut n c) :
    qcut n (fun x => c (g.inverse.moveProper x)) := by
  obtain ⟨v, hv, rfl⟩ := hc
  refine ⟨transport g.moveProper v, (dyadic_chain ops).2 _ _ _ hv, ?_⟩
  have h₁ (x : Proper) : g.moveProper (g.inverse.moveProper x) = x := by
    apply Subtype.ext
    exact g.right_inv x.1
  have h₂ (x : Proper) : g.inverse.moveProper (g.moveProper x) = x := by
    apply Subtype.ext
    exact g.left_inv x.1
  exact funext (coefficient_transport _ _ h₁ h₂ v)

/-- Strictly descending invariant subspaces of the actual rational
finitely-supported coefficient module of proper nonempty elements.
The modeled group is precisely all Boolean automorphisms of the
finite-prefix algebra; oligomorphy of that structure is a separate step. -/
theorem rational_dyadic_chain :
    (∀ n, ∃ c : Coefficients Proper, qcut n c.1 ∧ ¬ qcut (n + 1) c.1) ∧
    (∀ m n (c : Coefficients Proper), m ≤ n → qcut n c.1 → qcut m c.1) ∧
    (∀ n, qcut n (fun _ => 0)) ∧
    (∀ n (c d : Coefficients Proper), qcut n c.1 → qcut n d.1 →
      qcut n (fun x => c.1 x + d.1 x)) ∧
    (∀ n (c d : Coefficients Proper), qcut n c.1 → qcut n d.1 →
      qcut n (fun x => c.1 x - d.1 x)) ∧
    (∀ n a (c : Coefficients Proper), qcut n c.1 → qcut n (fun x => a * c.1 x)) ∧
    (∀ n (g : Auto) (c : Coefficients Proper), qcut n c.1 →
      qcut n (fun x => c.1 (g.inverse.moveProper x))) := by
  refine ⟨?_, ?_, qcut_zero, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨v, hv, hstop⟩ := (dyadic_chain ops).1 n
    refine ⟨⟨coeff v, coefficient_supported hv.1⟩, ⟨v, hv, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    have hwv := coefficient_injective hw.1 hv.1 e
    rw [hwv] at hw
    exact hstop hw
  · intro m n c h hc
    exact qcut_mono h hc
  · intro n c d hc hd
    exact qcut_add hc hd
  · intro n c d hc hd
    exact qcut_sub hc hd
  · intro n a c hc
    exact qcut_smul a hc
  · intro n g c hc
    exact qcut_automorphism g hc

end LICSBooleanQ3.Light.NativeRat

#print axioms LICSBooleanQ3.Light.NativeRat.natCast_injective
#print axioms LICSBooleanQ3.Light.NativeRat.evalList_delta
#print axioms LICSBooleanQ3.Light.NativeRat.coefficient_supported
#print axioms LICSBooleanQ3.Light.NativeRat.coefficient_injective
#print axioms LICSBooleanQ3.Light.NativeRat.to_from
#print axioms LICSBooleanQ3.Light.NativeRat.from_to
#print axioms LICSBooleanQ3.Light.NativeRat.qcut_automorphism
#print axioms LICSBooleanQ3.Light.NativeRat.rational_dyadic_chain

-- Fresh reconstruction Draft2. Append after exact NativeRat-Combined-R2.
namespace LICSBooleanQ3.Light.Cantor

universe u

structure Prefix where
  len : Nat
  bits : Fin len → Bool

def Prefix.has (p : Prefix) (x : Point) : Prop :=
  ∀ i : Fin p.len, x i.val = p.bits i

def Prefix.push (p : Prefix) (b : Bool) : Prefix where
  len := p.len + 1
  bits i := if hi : i.val < p.len then p.bits ⟨i.val, hi⟩ else b

theorem Prefix.push_spec (p : Prefix) (b : Bool) (x : Point) :
    (p.push b).has x ↔ p.has x ∧ x p.len = b := by
  constructor
  · intro h
    constructor
    · intro i
      have e := h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
      simpa [Prefix.push, i.isLt] using e
    · have e := h ⟨p.len, Nat.lt_succ_self _⟩
      simpa [Prefix.push] using e
  · rintro ⟨h, he⟩ i
    change x i.val = if hi : i.val < p.len then p.bits ⟨i.val, hi⟩ else b
    by_cases hi : i.val < p.len
    · rw [dif_pos hi]
      exact h ⟨i.val, hi⟩
    · rw [dif_neg hi]
      have hb : i.val < p.len + 1 := i.isLt
      have e : i.val = p.len := by omega
      simpa only [e] using he

def Prefix.drop (p : Prefix) (x : Point) : Point := fun i => x (p.len + i)

def Prefix.attach (p : Prefix) (tail : Point) : Point :=
  fun i => if hi : i < p.len then p.bits ⟨i, hi⟩ else tail (i - p.len)

theorem Prefix.has_attach (p : Prefix) (t : Point) : p.has (p.attach t) := by
  intro i
  simp [Prefix.attach, i.isLt]

theorem Prefix.drop_attach (p : Prefix) (t : Point) : p.drop (p.attach t) = t := by
  funext i
  change (if hi : p.len + i < p.len then p.bits ⟨p.len + i, hi⟩
    else t (p.len + i - p.len)) = t i
  have hn : ¬ p.len + i < p.len := by omega
  rw [dif_neg hn]
  exact congrArg t (by omega)

theorem Prefix.attach_drop (p : Prefix) (x : Point) (h : p.has x) :
    p.attach (p.drop x) = x := by
  funext i
  by_cases hi : i < p.len
  · simpa [Prefix.attach, hi] using (h ⟨i, hi⟩).symm
  · simp only [Prefix.attach, dif_neg hi, Prefix.drop]
    exact congrArg x (by omega)

theorem Prefix.attach_preserves (p : Prefix) {n : Nat} {x y : Point}
    (h : EqPrefix n x y) : EqPrefix n (p.attach x) (p.attach y) := by
  intro i hi
  by_cases hlt : i < p.len
  · simp [Prefix.attach, hlt]
  · simp only [Prefix.attach, dif_neg hlt]
    exact h (i - p.len) (by omega)

theorem Prefix.has_of_agree (p : Prefix) {m : Nat} (hm : p.len ≤ m)
    {x y : Point} (h : EqPrefix m x y) (hx : p.has x) : p.has y := by
  intro i
  exact (h i.val (Nat.lt_of_lt_of_le i.isLt hm)).symm.trans (hx i)

def covered (l : List Prefix) (x : Point) : Prop :=
  ∃ p, p ∈ l ∧ p.has x

def Disjoint : List Prefix → Prop
  | [] => True
  | p :: l => (∀ q, q ∈ l → ∀ x, ¬ (p.has x ∧ q.has x)) ∧ Disjoint l

def splitHead : List Prefix → List Prefix
  | [] => []
  | p :: l => p.push false :: p.push true :: l

theorem covered_cons (p : Prefix) (l : List Prefix) (x : Point) :
    covered (p :: l) x ↔ p.has x ∨ covered l x := by
  constructor
  · rintro ⟨q, hq, hx⟩
    rcases List.mem_cons.mp hq with e | hl
    · exact Or.inl (e ▸ hx)
    · exact Or.inr ⟨q, hl, hx⟩
  · rintro (h | ⟨q, hq, hx⟩)
    · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), h⟩
    · exact ⟨q, List.mem_cons.mpr (Or.inr hq), hx⟩

theorem splitHead_covers (l : List Prefix) (x : Point) :
    covered (splitHead l) x ↔ covered l x := by
  cases l with
  | nil => rfl
  | cons p l =>
      simp only [splitHead, covered_cons, Prefix.push_spec]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | hl)
        · exact Or.inl hp
        · exact Or.inl hp
        · exact Or.inr hl
      · rintro (hp | hl)
        · cases x p.len with
          | false => exact Or.inl ⟨hp, rfl⟩
          | true => exact Or.inr (Or.inl ⟨hp, rfl⟩)
        · exact Or.inr (Or.inr hl)

theorem splitHead_disjoint (l : List Prefix) (h : Disjoint l) :
    Disjoint (splitHead l) := by
  cases l with
  | nil => exact trivial
  | cons p l =>
      change (∀ q, q ∈ p.push true :: l → ∀ x,
        ¬ ((p.push false).has x ∧ q.has x)) ∧
        (∀ q, q ∈ l → ∀ x, ¬ ((p.push true).has x ∧ q.has x)) ∧ Disjoint l
      have hp : ∀ q, q ∈ l → ∀ x, ¬ (p.has x ∧ q.has x) := h.1
      refine ⟨?_, ?_, h.2⟩
      · intro q hq x hx
        have neg := (p.push_spec false x).1 hx.1
        rcases List.mem_cons.mp hq with e | e
        · have hq' : (p.push true).has x := e ▸ hx.2
          have pos := (p.push_spec true x).1 hq'
          exact Bool.noConfusion (neg.2.symm.trans pos.2)
        · exact hp q e x ⟨neg.1, hx.2⟩
      · intro q hq x hx
        exact hp q hq x ⟨((p.push_spec true x).1 hx.1).1, hx.2⟩

theorem splitHead_length (l : List Prefix) (h : 0 < l.length) :
    (splitHead l).length = l.length + 1 := by
  cases l with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons p t => rfl

def inflate (l : List Prefix) : Nat → List Prefix
  | 0 => l
  | n + 1 => splitHead (inflate l n)

theorem inflate_covers (l : List Prefix) (n : Nat) (x : Point) :
    covered (inflate l n) x ↔ covered l x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (splitHead_covers (inflate l n) x).trans ih

theorem inflate_disjoint (l : List Prefix) (n : Nat) (h : Disjoint l) :
    Disjoint (inflate l n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact splitHead_disjoint _ ih

theorem inflate_length (l : List Prefix) (n : Nat) (hl : 0 < l.length) :
    (inflate l n).length = l.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hpos : 0 < (inflate l n).length := by omega
      change (splitHead (inflate l n)).length = l.length + (n + 1)
      rw [splitHead_length _ hpos, ih]
      omega

theorem equalize_finite_cylinder_covers
    (A B : List Prefix) (hA : 0 < A.length) (hB : 0 < B.length)
    (dA : Disjoint A) (dB : Disjoint B) :
    ∃ A' B', A'.length = B'.length ∧ Disjoint A' ∧ Disjoint B' ∧
      (∀ x, covered A' x ↔ covered A x) ∧ (∀ x, covered B' x ↔ covered B x) := by
  let m := max A.length B.length
  refine ⟨inflate A (m - A.length), inflate B (m - B.length), ?_,
    inflate_disjoint _ _ dA, inflate_disjoint _ _ dB,
    inflate_covers _ _, inflate_covers _ _⟩
  rw [inflate_length _ _ hA, inflate_length _ _ hB]
  have ha : A.length ≤ m := Nat.le_max_left _ _
  have hb : B.length ≤ m := Nat.le_max_right _ _
  omega

/-- After equalization in every Venn atom, index its two combined
prefix partitions by matched labels. The common finite bound can
always be chosen as the maximum of all these finite prefix lengths. -/
structure MatchedPartition (ι : Type u) where
  left : ι → Prefix
  right : ι → Prefix
  left_cover : ∀ x, ∃ i, (left i).has x
  right_cover : ∀ x, ∃ i, (right i).has x
  left_unique : ∀ x i j, (left i).has x → (left j).has x → i = j
  right_unique : ∀ x i j, (right i).has x → (right j).has x → i = j
  bound : Nat
  left_bound : ∀ i, (left i).len ≤ bound
  right_bound : ∀ i, (right i).len ≤ bound

noncomputable def label {ι : Type u} (p : ι → Prefix)
    (hc : ∀ x, ∃ i, (p i).has x) (x : Point) : ι :=
  Classical.choose (hc x)

theorem label_has {ι : Type u} (p : ι → Prefix)
    (hc : ∀ x, ∃ i, (p i).has x) (x : Point) :
    (p (label p hc x)).has x := Classical.choose_spec (hc x)

noncomputable def paste {ι : Type u} (p q : ι → Prefix)
    (hc : ∀ x, ∃ i, (p i).has x) (x : Point) : Point :=
  let i := label p hc x
  (q i).attach ((p i).drop x)

theorem paste_inverse {ι : Type u} (p q : ι → Prefix)
    (hp : ∀ x, ∃ i, (p i).has x) (hq : ∀ x, ∃ i, (q i).has x)
    (u : ∀ x i j, (q i).has x → (q j).has x → i = j)
    (x : Point) : paste q p hq (paste p q hp x) = x := by
  let y := paste p q hp x
  let i := label p hp x
  have hy : (q i).has y := (q i).has_attach _
  have hlabel : label q hq y = i := u y _ _ (label_has q hq y) hy
  change (p (label q hq y)).attach ((q (label q hq y)).drop y) = x
  rw [hlabel]
  change (p i).attach ((q i).drop ((q i).attach ((p i).drop x))) = x
  rw [Prefix.drop_attach]
  exact (p i).attach_drop x (label_has p hp x)

def UniformPrefix (f : Point → Point) : Prop :=
  ∀ n, ∃ m, ∀ x y, EqPrefix m x y → EqPrefix n (f x) (f y)

theorem paste_uniform {ι : Type u} (p q : ι → Prefix)
    (hp : ∀ x, ∃ i, (p i).has x)
    (u : ∀ x i j, (p i).has x → (p j).has x → i = j)
    (bound : Nat) (hbound : ∀ i, (p i).len ≤ bound) :
    UniformPrefix (paste p q hp) := by
  intro n
  refine ⟨bound + n, ?_⟩
  intro x y h
  let i := label p hp x
  have hy : (p i).has y := (p i).has_of_agree (hbound i)
    (fun j hj => h j (by omega)) (label_has p hp x)
  have e : label p hp y = i := u y _ _ (label_has p hp y) hy
  change EqPrefix n ((q i).attach ((p i).drop x))
    ((q (label p hp y)).attach ((p (label p hp y)).drop y))
  rw [e]
  apply Prefix.attach_preserves
  intro j hj
  have hpi := hbound i
  exact h ((p i).len + j) (by omega)

def pullAlgebra (f : Point → Point) (hf : UniformPrefix f) (A : Algebra) : Algebra :=
  ⟨fun x => A.1 (f x), by
    obtain ⟨n, hn⟩ := A.2
    obtain ⟨m, hm⟩ := hf n
    exact ⟨m, fun x y h => hn (f x) (f y) (hm x y h)⟩⟩

noncomputable def MatchedPartition.forward {ι : Type u} (s : MatchedPartition ι) :
    Point → Point := paste s.left s.right s.left_cover

noncomputable def MatchedPartition.backward {ι : Type u} (s : MatchedPartition ι) :
    Point → Point := paste s.right s.left s.right_cover

theorem MatchedPartition.left_inv {ι : Type u} (s : MatchedPartition ι) (x : Point) :
    s.backward (s.forward x) = x :=
  paste_inverse s.left s.right s.left_cover s.right_cover s.right_unique x

theorem MatchedPartition.right_inv {ι : Type u} (s : MatchedPartition ι) (x : Point) :
    s.forward (s.backward x) = x :=
  paste_inverse s.right s.left s.right_cover s.left_cover s.left_unique x

theorem MatchedPartition.forward_uniform {ι : Type u} (s : MatchedPartition ι) :
    UniformPrefix s.forward :=
  paste_uniform _ _ s.left_cover s.left_unique s.bound s.left_bound

theorem MatchedPartition.backward_uniform {ι : Type u} (s : MatchedPartition ι) :
    UniformPrefix s.backward :=
  paste_uniform _ _ s.right_cover s.right_unique s.bound s.right_bound

noncomputable def MatchedPartition.booleanAuto {ι : Type u} (s : MatchedPartition ι) :
    Auto where
  forward := pullAlgebra s.backward s.backward_uniform
  backward := pullAlgebra s.forward s.forward_uniform
  left_inv A := Algebra.ext_pred _ _ (fun x => by
    change A.1 (s.backward (s.forward x)) ↔ A.1 x
    rw [s.left_inv])
  right_inv A := Algebra.ext_pred _ _ (fun x => by
    change A.1 (s.forward (s.backward x)) ↔ A.1 x
    rw [s.right_inv])
  map_bot := Subtype.ext rfl
  map_top := Subtype.ext rfl
  map_cup _ _ := Subtype.ext rfl
  map_cap _ _ := Subtype.ext rfl

/-- Each matched pair has the same finite Venn-pattern label. -/
theorem MatchedPartition.preserves_tag {ι : Type u} {Tag : Type u}
    (s : MatchedPartition ι) (labelOf : ι → Tag) (before after : Point → Tag)
    (hl : ∀ x i, (s.left i).has x → before x = labelOf i)
    (hr : ∀ x i, (s.right i).has x → after x = labelOf i)
    (x : Point) : after (s.forward x) = before x := by
  let i := label s.left s.left_cover x
  have hl' := hl x i (label_has s.left s.left_cover x)
  have hr' := hr (s.forward x) i ((s.right i).has_attach _)
  exact hr'.trans hl'.symm

end LICSBooleanQ3.Light.Cantor


namespace LICSBooleanQ3.Light.Cantor
namespace Recovery

abbrev Mask (n : Nat) := Fin n → Bool

def mcons {n : Nat} (b : Bool) (s : Mask n) : Mask (n + 1) :=
  fun i => Fin.cases b s i

def codes : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (codes n).map (mcons false) ++ (codes n).map (mcons true)

theorem rebuild_mask {n : Nat} (s : Mask (n + 1)) :
    mcons (s 0) (fun j => s j.succ) = s := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem complete_codes : ∀ (n : Nat) (s : Mask n), s ∈ codes n := by
  intro n
  induction n with
  | zero =>
      intro s
      have e : (fun i : Fin 0 => (Fin.elim0 i : Bool)) = s := by
        funext i
        exact Fin.elim0 i
      exact List.mem_cons.mpr (Or.inl e.symm)
  | succ n ih =>
      intro s
      have htail := ih (fun j => s j.succ)
      have hs := rebuild_mask s
      change s ∈ (codes n).map (mcons false) ++ (codes n).map (mcons true)
      cases hb : s 0 with
      | false =>
          rw [hb] at hs
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, htail, hs⟩))
      | true =>
          rw [hb] at hs
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, htail, hs⟩))

theorem mcons_inj {n : Nat} {b : Bool} {a c : Mask n}
    (e : mcons b a = mcons b c) : a = c := by
  funext i
  exact congrFun e i.succ

theorem codes_nodup (n : Nat) : (codes n).Nodup := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
      change ((codes n).map (mcons false) ++ (codes n).map (mcons true)).Nodup
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.map (mcons false) (fun _ _ h e => h (mcons_inj e)) ih
      · exact List.Pairwise.map (mcons true) (fun _ _ h e => h (mcons_inj e)) ih
      · intro a ha b hb e
        obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
        exact Bool.noConfusion (congrFun e 0)

private def sep (p q : Prefix) : Prop :=
  ∀ x, ¬ (p.has x ∧ q.has x)

private theorem disjoint_pairwise (l : List Prefix) :
    Disjoint l ↔ List.Pairwise sep l := by
  induction l with
  | nil => simp [Disjoint]
  | cons p l ih =>
      change ((∀ q, q ∈ l → sep p q) ∧ Disjoint l) ↔
        List.Pairwise sep (p :: l)
      rw [List.pairwise_cons, ih]

private theorem get_mem {A : Type} (l : List A) (i : Fin l.length) : l.get i ∈ l := by
  exact List.getElem_mem i.isLt

private theorem disjoint_index (l : List Prefix) (h : Disjoint l)
    (x : Point) (i j : Fin l.length)
    (hi : (l.get i).has x) (hj : (l.get j).has x) : i = j := by
  have p := List.pairwise_iff_getElem.mp ((disjoint_pairwise l).mp h)
  by_cases he : i.val = j.val
  · exact Fin.ext he
  · exfalso
    by_cases hlt : i.val < j.val
    · exact p i.val j.val i.isLt j.isLt hlt x ⟨hi, hj⟩
    · have hgt : j.val < i.val := by omega
      exact p j.val i.val j.isLt i.isLt hgt x ⟨hj, hi⟩

def grid (n : Nat) : List Prefix := (codes n).map (fun b => ⟨n, b⟩)

theorem grid_size {n : Nat} {p : Prefix} (hp : p ∈ grid n) : p.len = n := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  rfl

theorem grid_covers (n : Nat) (x : Point) : covered (grid n) x := by
  let b : Mask n := fun i => x i.val
  exact ⟨⟨n, b⟩, List.mem_map.mpr ⟨b, complete_codes n b, rfl⟩, fun _ => rfl⟩

theorem grid_disjoint (n : Nat) : Disjoint (grid n) := by
  apply (disjoint_pairwise _).mpr
  exact List.Pairwise.map (fun b : Mask n => (⟨n, b⟩ : Prefix))
    (fun a b hn x h => hn (funext (fun i => (h.1 i).symm.trans (h.2 i))))
    (codes_nodup n)

theorem tuple_depth :
    ∀ d (A : Fin d → Algebra), ∃ n, ∀ i x y, EqPrefix n x y → ((A i).1 x ↔ (A i).1 y) := by
  intro d
  induction d with
  | zero =>
      intro A
      exact ⟨0, fun i => Fin.elim0 i⟩
  | succ d ih =>
      intro A
      obtain ⟨m, hm⟩ := (A 0).2
      obtain ⟨n, hn⟩ := ih (fun i => A i.succ)
      refine ⟨max m n, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro x y h
        exact hm x y (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))
      · intro x y h
        exact hn j x y (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))

noncomputable def vtag {d : Nat} (A : Fin d → Algebra) (x : Point) : Mask d := by
  classical
  exact fun i => decide ((A i).1 x)

theorem vtag_true {d : Nat} (A : Fin d → Algebra) (x : Point) (i : Fin d) :
    vtag A x i = true ↔ (A i).1 x := by
  classical
  simp [vtag]

theorem vtag_false {d : Nat} (A : Fin d → Algebra) (x : Point) (i : Fin d) :
    vtag A x i = false ↔ ¬ (A i).1 x := by
  classical
  simp [vtag]

theorem tag_constant {d n : Nat} (A : Fin d → Algebra)
    (h : ∀ i x y, EqPrefix n x y → ((A i).1 x ↔ (A i).1 y))
    (x y : Point) (e : EqPrefix n x y) : vtag A x = vtag A y := by
  classical
  funext i
  change decide ((A i).1 x) = decide ((A i).1 y)
  by_cases hx : (A i).1 x
  · have hy := (h i x y e).mp hx
    simp [hx, hy]
  · have hy : ¬ (A i).1 y := fun hy => hx ((h i x y e).mpr hy)
    simp [hx, hy]

def origin : Point := fun _ => false

noncomputable def selects {d : Nat} (A : Fin d → Algebra) (m : Mask d) (p : Prefix) : Bool := by
  classical
  exact decide (vtag A (p.attach origin) = m)

theorem selects_true {d : Nat} (A : Fin d → Algebra) (m : Mask d) (p : Prefix) :
    selects A m p = true ↔ vtag A (p.attach origin) = m := by
  classical
  simp [selects]

noncomputable def slice {d : Nat} (A : Fin d → Algebra) (n : Nat) (m : Mask d) :
    List Prefix := (grid n).filter (selects A m)

theorem slice_disjoint {d : Nat} (A : Fin d → Algebra) (n : Nat) (m : Mask d) :
    Disjoint (slice A n m) := by
  exact (disjoint_pairwise _).mpr
    (List.Pairwise.filter (selects A m) ((disjoint_pairwise _).mp (grid_disjoint n)))

theorem slice_length_bound {d : Nat} (A : Fin d → Algebra) (n : Nat) (m : Mask d) :
    (slice A n m).length ≤ (grid n).length :=
  List.length_filter_le _ _

private theorem tag_on_cylinder {d n : Nat} (A : Fin d → Algebra)
    (h : ∀ i x y, EqPrefix n x y → ((A i).1 x ↔ (A i).1 y))
    {p : Prefix} (hp : p.len = n) {x : Point} (hx : p.has x) :
    vtag A x = vtag A (p.attach origin) := by
  apply tag_constant A h
  intro i hi
  have hlt : i < p.len := by simpa only [hp] using hi
  exact (hx ⟨i, hlt⟩).trans ((p.has_attach origin) ⟨i, hlt⟩).symm

theorem slice_covers {d n : Nat} (A : Fin d → Algebra)
    (h : ∀ i x y, EqPrefix n x y → ((A i).1 x ↔ (A i).1 y))
    (m : Mask d) (x : Point) : covered (slice A n m) x ↔ vtag A x = m := by
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨hg, ht⟩ := List.mem_filter.mp hp
    exact (tag_on_cylinder A h (grid_size hg) hx).trans ((selects_true A m p).mp ht)
  · intro e
    obtain ⟨p, hg, hx⟩ := grid_covers n x
    refine ⟨p, List.mem_filter.mpr ⟨hg, ?_⟩, hx⟩
    exact (selects_true A m p).mpr ((tag_on_cylinder A h (grid_size hg) hx).symm.trans e)

def enlarge (l r : List Prefix) : List Prefix := inflate l (r.length - l.length)

theorem enlarge_covers (l r : List Prefix) (x : Point) :
    covered (enlarge l r) x ↔ covered l x := inflate_covers _ _ _

theorem enlarge_disjoint (l r : List Prefix) (dl : Disjoint l) :
    Disjoint (enlarge l r) := inflate_disjoint _ _ dl

private theorem covered_positive (l : List Prefix) :
    (∃ x, covered l x) ↔ 0 < l.length := by
  cases l with
  | nil =>
      constructor
      · rintro ⟨_, p, hp, _⟩
        exact (List.not_mem_nil hp).elim
      · intro h
        exact (Nat.lt_irrefl 0 h).elim
  | cons p l =>
      constructor
      · intro _
        exact Nat.zero_lt_succ _
      · intro _
        exact ⟨p.attach origin, p, List.mem_cons.mpr (Or.inl rfl), p.has_attach origin⟩

private theorem enlarge_equal (l r : List Prefix) (e : 0 < l.length ↔ 0 < r.length) :
    (enlarge l r).length = (enlarge r l).length := by
  cases l with
  | nil =>
      cases r with
      | nil => rfl
      | cons p s => exact (Nat.lt_irrefl 0 (e.mpr (Nat.zero_lt_succ s.length))).elim
  | cons p s =>
      cases r with
      | nil => exact (Nat.lt_irrefl 0 (e.mp (Nat.zero_lt_succ s.length))).elim
      | cons q u =>
          have hp : 0 < (p :: s).length := Nat.zero_lt_succ _
          have hq : 0 < (q :: u).length := Nat.zero_lt_succ _
          unfold enlarge
          rw [inflate_length (p :: s) _ hp, inflate_length (q :: u) _ hq]
          omega

private theorem splitHead_bound (l : List Prefix) (n : Nat)
    (h : ∀ p ∈ l, p.len ≤ n) : ∀ p ∈ splitHead l, p.len ≤ n + 1 := by
  cases l with
  | nil =>
      intro p hp
      exact (List.not_mem_nil hp).elim
  | cons p l =>
      intro q hq
      have hp := h p (List.mem_cons.mpr (Or.inl rfl))
      change q ∈ p.push false :: p.push true :: l at hq
      rcases List.mem_cons.mp hq with e | hq
      · subst q
        exact Nat.succ_le_succ hp
      · rcases List.mem_cons.mp hq with e | hq
        · subst q
          exact Nat.succ_le_succ hp
        · exact Nat.le_trans (h q (List.mem_cons.mpr (Or.inr hq))) (Nat.le_succ _)

private theorem inflate_bound (l : List Prefix) (n k : Nat)
    (h : ∀ p ∈ l, p.len ≤ n) : ∀ p ∈ inflate l k, p.len ≤ n + k := by
  induction k with
  | zero => simpa [inflate] using h
  | succ j ih =>
      change ∀ p ∈ splitHead (inflate l j), p.len ≤ n + (j + 1)
      simpa only [Nat.add_assoc] using splitHead_bound (inflate l j) (n + j) ih

def Realized {d : Nat} (A : Fin d → Algebra) (m : Mask d) : Prop :=
  ∃ x, vtag A x = m

/-- Explicit finite-prefix piecewise-tail extension of a finite Venn match.
    The two covers are equalized IN EACH realized atom; empty atoms are
    both empty. No Stone theorem and no Mathlib/Fintype are required. -/
theorem tuple_match {d : Nat} (A B : Fin d → Algebra)
    (h : ∀ m, Realized A m ↔ Realized B m) :
    ∃ g : Auto, ∀ i, g.forward (A i) = B i := by
  classical
  obtain ⟨n, hn⟩ := tuple_depth d A
  obtain ⟨m, hm⟩ := tuple_depth d B
  let L (z : Mask d) := slice A n z
  let R (z : Mask d) := slice B m z
  let LL (z : Mask d) := enlarge (L z) (R z)
  let RR (z : Mask d) := enlarge (R z) (L z)
  have hLc (z : Mask d) (x : Point) : covered (LL z) x ↔ vtag A x = z :=
    (enlarge_covers (L z) (R z) x).trans (slice_covers A hn z x)
  have hRc (z : Mask d) (x : Point) : covered (RR z) x ↔ vtag B x = z :=
    (enlarge_covers (R z) (L z) x).trans (slice_covers B hm z x)
  have len_eq (z : Mask d) : (LL z).length = (RR z).length := by
    apply enlarge_equal
    rw [← covered_positive (L z), ← covered_positive (R z)]
    exact (exists_congr (slice_covers A hn z)).trans
      ((h z).trans (exists_congr (slice_covers B hm z)).symm)
  let I := Sigma fun z : Mask d => Fin (LL z).length
  let lp (i : I) : Prefix := (LL i.1).get i.2
  let ri (i : I) : Fin (RR i.1).length := ⟨i.2.val, by
    rw [← len_eq i.1]
    exact i.2.isLt⟩
  let rp (i : I) : Prefix := (RR i.1).get (ri i)
  have lc : ∀ x, ∃ i : I, (lp i).has x := by
    intro x
    let z := vtag A x
    obtain ⟨p, hp, hx⟩ := (hLc z x).mpr rfl
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
    refine ⟨⟨z, ⟨j, hj⟩⟩, ?_⟩
    change ((LL z)[j]'hj).has x
    rw [he]
    exact hx
  have rc : ∀ x, ∃ i : I, (rp i).has x := by
    intro x
    let z := vtag B x
    obtain ⟨p, hp, hx⟩ := (hRc z x).mpr rfl
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
    have hl : j < (LL z).length := by rw [len_eq z]; exact hj
    refine ⟨⟨z, ⟨j, hl⟩⟩, ?_⟩
    change ((RR z)[j]'hj).has x
    rw [he]
    exact hx
  have ltg (x : Point) (i : I) (hx : (lp i).has x) : vtag A x = i.1 :=
    (hLc i.1 x).mp ⟨lp i, get_mem (LL i.1) i.2, hx⟩
  have rtg (x : Point) (i : I) (hx : (rp i).has x) : vtag B x = i.1 :=
    (hRc i.1 x).mp ⟨rp i, get_mem (RR i.1) (ri i), hx⟩
  have lu : ∀ x (i j : I), (lp i).has x → (lp j).has x → i = j := by
    intro x i j hi hj
    have e := (ltg x i hi).symm.trans (ltg x j hj)
    rcases i with ⟨a, ia⟩
    rcases j with ⟨b, jb⟩
    change a = b at e
    subst b
    have hd := enlarge_disjoint (L a) (R a) (slice_disjoint A n a)
    have e' : ia = jb := disjoint_index (LL a) hd x ia jb hi hj
    cases e'
    rfl
  have ru : ∀ x (i j : I), (rp i).has x → (rp j).has x → i = j := by
    intro x i j hi hj
    have e := (rtg x i hi).symm.trans (rtg x j hj)
    rcases i with ⟨a, ia⟩
    rcases j with ⟨b, jb⟩
    change a = b at e
    subst b
    have hd := enlarge_disjoint (R a) (L a) (slice_disjoint B m a)
    have e' : ri ⟨a, ia⟩ = ri ⟨a, jb⟩ :=
      disjoint_index (RR a) hd x _ _ hi hj
    have ev := congrArg (fun k : Fin (RR a).length => k.val) e'
    change ia.val = jb.val at ev
    have e'' : ia = jb := Fin.ext ev
    cases e''
    rfl
  let N := max n m + (grid n).length + (grid m).length
  have lbd (i : I) : (lp i).len ≤ N := by
    have depth : ∀ p ∈ L i.1, p.len ≤ n := by
      intro p hp
      have hg : p ∈ grid n := (List.mem_filter.mp hp).1
      rw [grid_size hg]
      exact Nat.le_refl _
    have v := inflate_bound (L i.1) n ((R i.1).length - (L i.1).length)
      depth (lp i) (get_mem (LL i.1) i.2)
    have b : (R i.1).length ≤ (grid m).length := slice_length_bound B m i.1
    have c := Nat.le_max_left n m
    apply Nat.le_trans v
    change n + ((R i.1).length - (L i.1).length) ≤
      max n m + (grid n).length + (grid m).length
    omega
  have rbd (i : I) : (rp i).len ≤ N := by
    have depth : ∀ p ∈ R i.1, p.len ≤ m := by
      intro p hp
      have hg : p ∈ grid m := (List.mem_filter.mp hp).1
      rw [grid_size hg]
      exact Nat.le_refl _
    have v := inflate_bound (R i.1) m ((L i.1).length - (R i.1).length)
      depth (rp i) (get_mem (RR i.1) (ri i))
    have b : (L i.1).length ≤ (grid n).length := slice_length_bound A n i.1
    have c := Nat.le_max_right n m
    apply Nat.le_trans v
    change m + ((L i.1).length - (R i.1).length) ≤
      max n m + (grid n).length + (grid m).length
    omega
  let p : MatchedPartition I := ⟨lp, rp, lc, rc, lu, ru, N, lbd, rbd⟩
  refine ⟨p.booleanAuto, fun i => ?_⟩
  apply Algebra.ext_pred
  intro y
  have hy := p.preserves_tag (fun j : I => j.1) (vtag A) (vtag B) ltg rtg (p.backward y)
  rw [p.right_inv] at hy
  have eq : vtag B y i = vtag A (p.backward y) i := congrFun hy i
  change (A i).1 (p.backward y) ↔ (B i).1 y
  constructor
  · intro hA
    exact (vtag_true B y i).mp (eq.trans ((vtag_true A _ i).mpr hA))
  · intro hB
    exact (vtag_true A _ i).mp (eq.symm.trans ((vtag_true B y i).mpr hB))

end Recovery
end LICSBooleanQ3.Light.Cantor

-- Fresh reconstruction Draft2. Append after BooleanQ3Recovery-PrefixAndMasks-Draft2.
namespace LICSBooleanQ3.Light.Cantor.Recovery

noncomputable def codeIndex {n : Nat} (b : Mask n) :
    {i : Fin (codes n).length // (codes n).get i = b} :=
  Classical.choice (by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (complete_codes n b)
    exact ⟨⟨⟨i, hi⟩, e⟩⟩)

theorem codeIndex_inj {n : Nat} {a b : Mask n}
    (h : (codeIndex a).1 = (codeIndex b).1) : a = b :=
  (codeIndex a).2.symm.trans
    ((congrArg (fun i => (codes n).get i) h).trans (codeIndex b).2)

noncomputable def profile {d : Nat} (A : Fin d → Algebra) :
    Mask (codes d).length := by
  classical
  exact fun i => decide (Realized A ((codes d).get i))

noncomputable def orbitCode {d : Nat} (A : Fin d → Algebra) :
    Fin (codes (codes d).length).length :=
  (codeIndex (profile A)).1

theorem orbitCode_sound {d : Nat} {A B : Fin d → Algebra}
    (h : orbitCode A = orbitCode B) :
    ∃ g : Auto, ∀ i, g.forward (A i) = B i := by
  classical
  apply tuple_match A B
  intro b
  let i := (codeIndex b).1
  have hcode : (codes d).get i = b := (codeIndex b).2
  have hprofile : profile A = profile B := codeIndex_inj h
  have e := congrFun hprofile i
  change decide (Realized A ((codes d).get i)) =
    decide (Realized B ((codes d).get i)) at e
  rw [hcode] at e
  constructor
  · intro ha
    exact of_decide_eq_true (e.symm.trans (decide_eq_true ha))
  · intro hb
    exact of_decide_eq_true (e.trans (decide_eq_true hb))

/-- Every finite tuple arity has a finite orbit-CLASS upper bound.
This is sufficient for oligomorphy; the code need not select representatives
or be injective across individual tuples. -/
theorem oligomorphic_by_finite_codes :
    ∀ d, ∃ N : Nat, ∃ c : (Fin d → Algebra) → Fin N,
      ∀ A B, c A = c B → ∃ g : Auto, ∀ i, g.forward (A i) = B i := by
  intro d
  exact ⟨(codes (codes d).length).length, orbitCode,
    fun _ _ h => orbitCode_sound h⟩

theorem proper_true (A : Proper) : ∃ x, A.1.1 x := by
  classical
  apply Classical.byContradiction
  intro h
  apply A.2.1
  apply Algebra.ext_pred
  intro x
  exact ⟨fun hx => False.elim (h ⟨x, hx⟩), False.elim⟩

theorem proper_false (A : Proper) : ∃ x, ¬ A.1.1 x := by
  classical
  apply Classical.byContradiction
  intro h
  apply A.2.2
  apply Algebra.ext_pred
  intro x
  exact ⟨fun _ => trivial, fun _ => Classical.byContradiction (fun hn => h ⟨x, hn⟩)⟩

private theorem finOne_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (by have h := i.isLt; omega)

private theorem unary_all_tags (A : Proper) (b : Mask 1) :
    Realized (fun _ : Fin 1 => A.1) b := by
  cases e : b 0 with
  | false =>
      obtain ⟨x, hx⟩ := proper_false A
      refine ⟨x, ?_⟩
      funext i
      rw [finOne_eq_zero i, e]
      exact (vtag_false _ x 0).mpr hx
  | true =>
      obtain ⟨x, hx⟩ := proper_true A
      refine ⟨x, ?_⟩
      funext i
      rw [finOne_eq_zero i, e]
      exact (vtag_true _ x 0).mpr hx

theorem proper_one_orbit (A B : Proper) : ∃ g : Auto, g.moveProper A = B := by
  obtain ⟨g, h⟩ := tuple_match (fun _ : Fin 1 => A.1) (fun _ : Fin 1 => B.1)
    (fun b => ⟨fun _ => unary_all_tags B b, fun _ => unary_all_tags A b⟩)
  exact ⟨g, Subtype.ext (h 0)⟩

noncomputable def codeLayer (n : Nat) : List Algebra :=
  (codes (codes n).length).map
    (fun t => fromCode n (fun s => t (codeIndex s).1))

theorem algebra_in_code_layer (A : Algebra) : ∃ n, A ∈ codeLayer n := by
  obtain ⟨n, f, hf⟩ := every_clopen_has_code A
  let t : Mask (codes n).length := fun i => f ((codes n).get i)
  refine ⟨n, List.mem_map.mpr ⟨t, complete_codes _ t, ?_⟩⟩
  have e : (fun s => t (codeIndex s).1) = f := by
    funext s
    exact congrArg f (codeIndex s).2
  change fromCode n (fun s => t (codeIndex s).1) = A
  rw [e]
  exact hf

private def pairCode (p : Nat × Nat) : Nat :=
  (p.1 + p.2) * (p.1 + p.2) + p.1

private theorem square_window {s t a b : Nat} (ha : a ≤ s) (h : s < t) :
    s * s + a < t * t + b := by
  have hm : (s + 1) * (s + 1) ≤ t * t := Nat.mul_le_mul h h
  have he : (s + 1) * (s + 1) = s * s + s + s + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

private theorem pairCode_inj {p q : Nat × Nat} (h : pairCode p = pairCode q) : p = q := by
  let s := p.1 + p.2
  let t := q.1 + q.2
  have he : s * s + p.1 = t * t + q.1 := h
  have hps : p.1 ≤ s := by dsimp [s]; omega
  have hqt : q.1 ≤ t := by dsimp [t]; omega
  have hst : ¬ s < t := fun hlt => (Nat.ne_of_lt (square_window hps hlt)) he
  have hts : ¬ t < s := fun hlt => (Nat.ne_of_lt (square_window hqt hlt)) he.symm
  have es : s = t := by omega
  rw [es] at he
  have e1 : p.1 = q.1 := Nat.add_left_cancel he
  apply Prod.ext e1
  dsimp [s, t] at es
  omega

noncomputable def enumerateAlgebra (n : Nat) : Algebra := by
  classical
  exact if h : ∃ p : Nat × Nat, pairCode p = n ∧ p.2 < (codeLayer p.1).length then
    (codeLayer (Classical.choose h).1).get
      ⟨(Classical.choose h).2, (Classical.choose_spec h).2⟩
  else bot

theorem enumerateAlgebra_surj : ∀ A : Algebra, ∃ n, enumerateAlgebra n = A := by
  classical
  intro A
  obtain ⟨n, hA⟩ := algebra_in_code_layer A
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hA
  let p : Nat × Nat := (n, j)
  let m := pairCode p
  have h : ∃ q : Nat × Nat, pairCode q = m ∧ q.2 < (codeLayer q.1).length :=
    ⟨p, rfl, hj⟩
  refine ⟨m, ?_⟩
  unfold enumerateAlgebra
  rw [dif_pos h]
  have eq : Classical.choose h = p := pairCode_inj (Classical.choose_spec h).1
  simpa only [eq, p, List.get_eq_getElem] using e

def Incl (A B : Algebra) : Prop := ∀ x, A.1 x → B.1 x

theorem incl_antisymm {A B : Algebra} (h : Incl A B) (k : Incl B A) : A = B :=
  Algebra.ext_pred A B (fun x => ⟨h x, k x⟩)

theorem incl_iff_cap {A B : Algebra} : Incl A B ↔ cap A B = A := by
  constructor
  · intro h
    exact Algebra.ext_pred _ _ (fun x => ⟨fun e => e.1, fun e => ⟨e, h x e⟩⟩)
  · intro e x h
    have h' : (cap A B).1 x := by rw [e]; exact h
    exact h'.2

theorem auto_incl_iff (g : Auto) (A B : Algebra) :
    Incl (g.forward A) (g.forward B) ↔ Incl A B := by
  rw [incl_iff_cap, incl_iff_cap, ← g.map_cap]
  exact ⟨g.inj, congrArg g.forward⟩

structure InclAuto where
  forward : Algebra → Algebra
  backward : Algebra → Algebra
  left_inv : ∀ A, backward (forward A) = A
  right_inv : ∀ A, forward (backward A) = A
  map_incl : ∀ A B, Incl (forward A) (forward B) ↔ Incl A B

private theorem bot_le (A : Algebra) : Incl bot A := fun _ h => False.elim h
private theorem le_top (A : Algebra) : Incl A top := fun _ _ => trivial
private theorem le_cup_left (A B : Algebra) : Incl A (cup A B) := fun _ h => Or.inl h
private theorem le_cup_right (A B : Algebra) : Incl B (cup A B) := fun _ h => Or.inr h
private theorem cap_le_left (A B : Algebra) : Incl (cap A B) A := fun _ h => h.1
private theorem cap_le_right (A B : Algebra) : Incl (cap A B) B := fun _ h => h.2
private theorem cup_le {A B C : Algebra} (h : Incl A C) (k : Incl B C) : Incl (cup A B) C :=
  fun x hx => hx.elim (h x) (k x)
private theorem le_cap {A B C : Algebra} (h : Incl A B) (k : Incl A C) : Incl A (cap B C) :=
  fun x hx => ⟨h x hx, k x hx⟩

def InclAuto.asBool (g : InclAuto) : Auto where
  forward := g.forward
  backward := g.backward
  left_inv := g.left_inv
  right_inv := g.right_inv
  map_bot := by
    apply incl_antisymm
    · have h := (g.map_incl bot (g.backward bot)).2 (bot_le _)
      rw [g.right_inv] at h
      exact h
    · exact bot_le _
  map_top := by
    apply incl_antisymm
    · exact le_top _
    · have h := (g.map_incl (g.backward top) top).2 (le_top _)
      rw [g.right_inv] at h
      exact h
  map_cup A B := by
    let Y := cup (g.forward A) (g.forward B)
    have ha : Incl A (g.backward Y) := (g.map_incl _ _).mp (by
      rw [g.right_inv]
      exact le_cup_left _ _)
    have hb : Incl B (g.backward Y) := (g.map_incl _ _).mp (by
      rw [g.right_inv]
      exact le_cup_right _ _)
    apply incl_antisymm
    · have e := (g.map_incl (cup A B) (g.backward Y)).mpr (cup_le ha hb)
      rw [g.right_inv] at e
      exact e
    · exact cup_le ((g.map_incl _ _).mpr (le_cup_left _ _))
        ((g.map_incl _ _).mpr (le_cup_right _ _))
  map_cap A B := by
    let Y := cap (g.forward A) (g.forward B)
    have ha : Incl (g.backward Y) A := (g.map_incl _ _).mp (by
      rw [g.right_inv]
      exact cap_le_left _ _)
    have hb : Incl (g.backward Y) B := (g.map_incl _ _).mp (by
      rw [g.right_inv]
      exact cap_le_right _ _)
    apply incl_antisymm
    · exact le_cap ((g.map_incl _ _).mpr (cap_le_left _ _))
        ((g.map_incl _ _).mpr (cap_le_right _ _))
    · have e := (g.map_incl (g.backward Y) (cap A B)).mpr (le_cap ha hb)
      rw [g.right_inv] at e
      exact e

def toIncl (g : Auto) : InclAuto :=
  ⟨g.forward, g.backward, g.left_inv, g.right_inv, auto_incl_iff g⟩

theorem oligomorphic_inclusion :
    ∀ d, ∃ N : Nat, ∃ c : (Fin d → Algebra) → Fin N,
      ∀ A B, c A = c B → ∃ g : InclAuto, ∀ i, g.forward (A i) = B i := by
  intro d
  obtain ⟨N, c, h⟩ := oligomorphic_by_finite_codes d
  refine ⟨N, c, ?_⟩
  intro A B e
  obtain ⟨g, hg⟩ := h A B e
  exact ⟨toIncl g, hg⟩

open LICSBooleanQ3.Light.NativeRat

theorem qcut_inclusion_invariant (g : InclAuto)
    (n : Nat) (c : Coefficients Proper) (h : qcut n c.1) :
    qcut n (fun x => c.1 (g.asBool.inverse.moveProper x)) :=
  qcut_automorphism g.asBool h

/-- Fresh source-complete candidate endpoint: the concrete finite-prefix
inclusion structure is countable and oligomorphic, its proper nonempty
elements form one orbit, and the established rational finite-support
subspaces are strict, closed, and invariant under ALL inclusion
automorphisms. This theorem needs a new validation receipt. -/
theorem section9_question3_counterexample :
    (∀ A : Algebra, ∃ n, enumerateAlgebra n = A) ∧
    (∀ d, ∃ N : Nat, ∃ c : (Fin d → Algebra) → Fin N,
      ∀ A B, c A = c B → ∃ g : InclAuto, ∀ i, g.forward (A i) = B i) ∧
    (∀ A B : Proper, ∃ g : InclAuto, g.asBool.moveProper A = B) ∧
    (∀ n, ∃ c : Coefficients Proper, qcut n c.1 ∧ ¬ qcut (n + 1) c.1) ∧
    (∀ m n (c : Coefficients Proper), m ≤ n → qcut n c.1 → qcut m c.1) ∧
    (∀ n, qcut n (fun _ => 0)) ∧
    (∀ n (c d : Coefficients Proper), qcut n c.1 → qcut n d.1 →
      qcut n (fun x => c.1 x + d.1 x)) ∧
    (∀ n (c d : Coefficients Proper), qcut n c.1 → qcut n d.1 →
      qcut n (fun x => c.1 x - d.1 x)) ∧
    (∀ n a (c : Coefficients Proper), qcut n c.1 →
      qcut n (fun x => a * c.1 x)) ∧
    (∀ n (g : InclAuto) (c : Coefficients Proper), qcut n c.1 →
      qcut n (fun x => c.1 (g.asBool.inverse.moveProper x))) := by
  obtain ⟨hs, hm, hz, ha, hsub, hsmul, _⟩ := rational_dyadic_chain
  refine ⟨enumerateAlgebra_surj, oligomorphic_inclusion, ?_, hs, hm, hz,
    ha, hsub, hsmul, ?_⟩
  · intro A B
    obtain ⟨g, hg⟩ := proper_one_orbit A B
    exact ⟨toIncl g, hg⟩
  · intro n g c h
    exact qcut_inclusion_invariant g n c h

end Recovery
end LICSBooleanQ3.Light.Cantor

#print axioms LICSBooleanQ3.Light.Cantor.Recovery.tuple_match
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.oligomorphic_by_finite_codes
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.proper_one_orbit
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.enumerateAlgebra_surj
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.InclAuto.asBool
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.oligomorphic_inclusion
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.qcut_inclusion_invariant
#print axioms LICSBooleanQ3.Light.Cantor.Recovery.section9_question3_counterexample
