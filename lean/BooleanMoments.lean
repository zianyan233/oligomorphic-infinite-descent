module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.ClopenBox
public import Mathlib.Topology.Order

@[expose] public section

open scoped MonoidAlgebra
open MonoidAlgebra

namespace BooleanMoments

noncomputable section

variable {K M : Type*} [Field K] [CommMonoid M]

def diff (a : M) : K[M] := MonoidAlgebra.single a 1 - 1

def cube (s : List M) : K[M] := (s.map diff).prod

def level (D : M → M → Prop) (n : ℕ) : Submodule K K[M] :=
  Submodule.span K {v | ∃ s : List M, s.length = n ∧ s.Pairwise D ∧ cube s = v}

theorem cube_mem (D : M → M → Prop) {n : ℕ} {s : List M}
    (hlen : s.length = n) (hD : s.Pairwise D) : cube s ∈ level (K := K) D n :=
  Submodule.subset_span ⟨s, hlen, hD, rfl⟩

theorem diff_mul (a b : M) :
    diff (K := K) a * diff b = diff (a * b) - diff a - diff b := by
  simp only [diff, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  abel

theorem descending (D : M → M → Prop)
    (merge : ∀ a b c, D a c → D b c → D (a * b) c) :
    ∀ n, level (K := K) D (n + 2) ≤ level D (n + 1) := by
  intro n
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, hp, rfl⟩
  obtain _ | ⟨a, _ | ⟨b, t⟩⟩ := s <;> simp at hs
  have ha := List.pairwise_cons.mp hp
  have hb := List.pairwise_cons.mp ha.2
  have h1 : (a :: t).Pairwise D :=
    List.pairwise_cons.mpr ⟨fun x hx => ha.1 x (by simp [hx]), hb.2⟩
  have h2 : ((a * b) :: t).Pairwise D :=
    List.pairwise_cons.mpr ⟨fun x hx => merge a b x (ha.1 x (by simp [hx])) (hb.1 x hx), hb.2⟩
  have ht : t.length = n := by omega
  have he : cube (K := K) (a :: b :: t) =
      cube ((a * b) :: t) - cube (a :: t) - cube (b :: t) := by
    simp only [cube, List.map_cons, List.prod_cons]
    rw [← mul_assoc, diff_mul, sub_mul, sub_mul]
  rw [he]
  exact (level D (n + 1)).sub_mem
    ((level D (n + 1)).sub_mem (cube_mem D (by simp [ht]) h2)
      (cube_mem D (by simp [ht]) h1))
    (cube_mem D (by simp [ht]) ha.2)

theorem invariant (D : M → M → Prop) (e : M ≃* M)
    (h : ∀ a b, D a b → D (e a) (e b)) (n : ℕ) {v : K[M]}
    (hv : v ∈ level D n) : mapDomainAlgHom K K e.toMonoidHom v ∈ level D n := by
  let f : K[M] →ₐ[K] K[M] := mapDomainAlgHom K K e.toMonoidHom
  change f v ∈ level D n
  have hl : level (K := K) D n ≤ (level D n).comap f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, hp, rfl⟩
    change f (cube s) ∈ level D n
    have he (t : List M) : f (cube t) = cube (t.map e) := by
      induction t with
      | nil => simp [cube]
      | cons a t ih =>
        change f (diff a * cube t) = diff (e a) * cube (t.map e)
        rw [map_mul, ih]
        congr 1
        simp only [diff, map_sub, map_one]
        have hsingle : f (MonoidAlgebra.single a (1 : K)) =
            MonoidAlgebra.single (e a) 1 := by
          change mapDomain e (MonoidAlgebra.single a (1 : K)) = _
          exact mapDomain_single
        rw [hsingle]
    rw [he]
    exact cube_mem D (by simpa using hs) (List.pairwise_map.mpr (hp.imp (fun hh => h _ _ hh)))
  exact hl hv

variable {X : Type*} (χ : X → M →* K)

def productChar {n : ℕ} (p : Fin n → X) : M →* K where
  toFun a := ∏ i, χ (p i) a
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

def probe {n : ℕ} (p : Fin n → X) : K[M] →ₐ[K] K :=
  MonoidAlgebra.lift K K M (productChar χ p)

theorem probe_diff {n : ℕ} (p : Fin n → X) (a : M) :
    probe χ p (diff a) = (∏ i, χ (p i) a) - 1 := by
  simp [probe, diff, MonoidAlgebra.lift_single, productChar]

theorem probe_cube {n : ℕ} (p : Fin n → X) (s : List M) :
    probe χ p (cube s) = (s.map (fun a => (∏ i, χ (p i) a) - 1)).prod := by
  induction s with
  | nil => simp [cube]
  | cons a s ih =>
    change probe χ p (diff a * cube s) = _
    rw [map_mul, probe_diff, ih]
    rfl

theorem annihilate (D : M → M → Prop)
    (hdisj : ∀ {a b}, D a b → ∀ x, χ x a = 1 ∨ χ x b = 1)
    {n : ℕ} (p : Fin n → X) :
    ∀ v ∈ level D (n + 1), probe χ p v = 0 := by
  have h : level (K := K) D (n + 1) ≤ LinearMap.ker (probe χ p).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, hp, rfl⟩
    change probe χ p (cube s) = 0
    classical
    have hm : ∃ a ∈ s, ∀ i, χ (p i) a = 1 := by
      by_contra! hno
      have hex (j : Fin s.length) : ∃ i, χ (p i) (s.get j) ≠ 1 := hno _ (List.get_mem s j)
      choose f hf using hex
      have hinj : Function.Injective f := by
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hor := hdisj (List.pairwise_iff_getElem.mp hp a b a.isLt b.isLt hlt) (p (f a))
          rcases hor with hh | hh
          · exact hf a hh
          · rw [hab] at hh
            exact hf b hh
        · have hor := hdisj (List.pairwise_iff_getElem.mp hp b a b.isLt a.isLt hlt) (p (f b))
          rcases hor with hh | hh
          · exact hf b hh
          · rw [← hab] at hh
            exact hf a hh
      have hcard := Fintype.card_le_of_injective f hinj
      simp [hs] at hcard
      omega
    obtain ⟨a, ha, hones⟩ := hm
    rw [probe_cube]
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    exact ⟨a, ha, by simp [hones]⟩
  intro v hv
  exact h hv

theorem separate (D : M → M → Prop)
    (hdisj : ∀ {a b}, D a b → ∀ x, χ x a = 1 ∨ χ x b = 1)
    {n : ℕ} {s : List M} (hs : s.length = n) (hp : s.Pairwise D)
    (p : Fin n → X) (hzero : ∀ a ∈ s, ∃ i, χ (p i) a = 0) :
    cube (K := K) s ∈ level D n ∧ cube (K := K) s ∉ level D (n + 1) := by
  refine ⟨cube_mem D hs hp, ?_⟩
  intro hc
  have hem := annihilate χ D hdisj p _ hc
  rw [probe_cube] at hem
  have hnon (a : M) (ha : a ∈ s) : (∏ i, χ (p i) a) - 1 = -1 := by
    obtain ⟨i, hi⟩ := hzero a ha
    classical
    have he : (∏ i, χ (p i) a) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [he]
  have he : (s.map (fun a => (∏ i, χ (p i) a) - 1)).prod = (-1 : K) ^ s.length := by
    rw [List.map_congr_left (g := fun _ => (-1 : K)) hnon, List.map_const',
      List.prod_replicate]
  rw [he] at hem
  exact (pow_ne_zero _ (by simp)) hem

end
end BooleanMoments

namespace BooleanMoments

noncomputable section

open TopologicalSpace

abbrev Cantor := ℕ → Bool

/-- The join monoid on a bounded join semilattice. -/
def JoinMonoid (A : Type*) := A

instance {A : Type*} [SemilatticeSup A] [OrderBot A] : CommMonoid (JoinMonoid A) where
  one := (⊥ : A)
  mul a b := (show A from (show A from a) ⊔ (show A from b))
  one_mul a := bot_sup_eq (show A from a)
  mul_one a := sup_bot_eq (show A from a)
  mul_assoc a b c := sup_assoc (show A from a) (show A from b) (show A from c)
  mul_comm a b := sup_comm (show A from a) (show A from b)

abbrev B := Clopens Cantor
abbrev C := JoinMonoid B

def asClopen (a : C) : B := a

def disj (a b : C) : Prop := Disjoint (asClopen a) (asClopen b)

theorem merge_disj (a b c : C) : disj a c → disj b c → disj (a * b) c :=
  fun ha hb => disjoint_sup_left.mpr ⟨ha, hb⟩

def avoid (K : Type*) [Field K] (x : Cantor) : C →* K := by
  classical
  refine { toFun := fun a => if x ∈ asClopen a then 0 else 1
           map_one' := ?_
           map_mul' := ?_ }
  · have h : x ∉ asClopen (1 : C) := Set.notMem_empty x
    exact ite_eq_right h
  · intro a b
    have h : x ∈ asClopen (a * b) ↔ x ∈ asClopen a ∨ x ∈ asClopen b := Iff.rfl
    by_cases ha : x ∈ asClopen a <;> by_cases hb : x ∈ asClopen b <;> simp [h, ha, hb]

theorem avoid_disj (K : Type*) [Field K] {a b : C} (h : disj a b) (x : Cantor) :
    avoid K x a = 1 ∨ avoid K x b = 1 := by
  by_cases ha : x ∈ asClopen a
  · have hb : x ∉ asClopen b := fun hb =>
      (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr h) ha hb)
    exact Or.inr (by simp [avoid, hb])
  · exact Or.inl (by simp [avoid, ha])

def block (i : ℕ) : B := by
  let cut (j : ℕ) (b : Bool) : Set Cantor := {x | x j = b}
  have hc (j : ℕ) (b : Bool) : IsClopen (cut j b) :=
    (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply j)
  exact ⟨cut i true ∩ ⋂ j ∈ Finset.range i, cut j false,
    (hc i true).inter (isClopen_biInter_finset (fun j _ => hc j false))⟩

theorem mem_block {i : ℕ} {x : Cantor} :
    x ∈ block i ↔ x i = true ∧ ∀ j < i, x j = false := by
  change x ∈ ({x : Cantor | x i = true} ∩ ⋂ j ∈ Finset.range i, {x : Cantor | x j = false}) ↔ _
  simp

theorem blocks_disjoint {i j : ℕ} (h : i < j) : disj (block i) (block j) := by
  apply Clopens.coe_disjoint.mp
  refine Set.disjoint_left.mpr (fun x hi hj => ?_)
  exact Bool.noConfusion ((mem_block.mp hi).1.symm.trans ((mem_block.mp hj).2 i h))

def point (i : ℕ) : Cantor := fun j => decide (j = i)

theorem point_in_block (i : ℕ) : point i ∈ block i := by
  rw [mem_block]
  exact ⟨by simp [point], fun j h => by simp [point, Nat.ne_of_lt h]⟩

def autMonoid (e : B ≃o B) : C ≃* C where
  toEquiv := e.toEquiv
  map_mul' := e.map_sup

theorem aut_preserves_disj (e : B ≃o B) (a b : C) (h : disj a b) :
    disj (autMonoid e a) (autMonoid e b) := by
  change Disjoint (e (asClopen a)) (e (asClopen b))
  have he : asClopen a ⊓ asClopen b = ⊥ := disjoint_iff.mp h
  rw [disjoint_iff, ← e.map_inf, he, e.map_bot]

theorem clopens_countable : Countable B :=
  TopologicalSpace.Clopens.countable_iff_secondCountable.mpr inferInstance

/-- For the clopen Boolean algebra of Cantor space the free module on
single clopens has invariant submodules with a strict drop at each index. -/
theorem cantor_infinite_descent (K : Type*) [Field K] :
    ∃ W : ℕ → Submodule K K[C],
      (∀ n, W (n + 1) < W n) ∧
      (∀ n (e : B ≃o B) v, v ∈ W n →
        mapDomainAlgHom K K (autMonoid e).toMonoidHom v ∈ W n) := by
  refine ⟨fun n => level disj (n + 1), ?_, ?_⟩
  · intro n
    apply lt_of_le_not_ge (descending disj merge_disj n)
    let s : List C := List.ofFn (fun i : Fin (n + 1) => block i)
    have hs : s.length = n + 1 := List.length_ofFn
    have hp : s.Pairwise disj :=
      List.pairwise_ofFn.mpr (fun {_ _} h => blocks_disjoint h)
    classical
    have h := separate (avoid K) disj (fun h => avoid_disj K h) hs hp
      (fun i => point i) (by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact ⟨i, by change (if point i ∈ block i then (0 : K) else 1) = 0
                     simp [point_in_block]⟩)
    exact fun hge => h.2 (hge h.1)
  · intro n e v hv
    exact invariant disj (autMonoid e) (aut_preserves_disj e) (n + 1) hv

/-- The auxiliary ring structure does not quotient the free vector space. -/
def freeCoefficients (K : Type*) [Field K] : K[C] ≃ₗ[K] B →₀ K :=
  MonoidAlgebra.coeffLinearEquiv K

/-- The characteristic-zero specialization has a chain indexed by every natural number. -/
theorem rational_counterexample :
    ∃ W : ℕ → Submodule ℚ ℚ[C], StrictAnti W ∧
      ∀ n (e : B ≃o B) v, v ∈ W n →
        mapDomainAlgHom ℚ ℚ (autMonoid e).toMonoidHom v ∈ W n := by
  obtain ⟨W, hdesc, hinv⟩ := cantor_infinite_descent ℚ
  exact ⟨W, strictAnti_nat_of_succ_lt hdesc, hinv⟩

end
end BooleanMoments
