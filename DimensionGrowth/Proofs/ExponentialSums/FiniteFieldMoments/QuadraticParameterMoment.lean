/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-! A fixed geometric parameter in the quadratic field of definition.
On its fibre the extension quantifier in `Claim.detectTopWeight` sees only even degrees. -/

public noncomputable section
open Module IntermediateField
open scoped Classical
namespace DimensionGrowth

theorem exists_quadraticParameter (k : Type) [Field k] [Fintype k] :
    ∃ α : Alg k, ∀ (E : Type) [Field E] [Algebra k E] [FiniteDimensional k E]
      (ι : E →ₐ[k] Alg k), α ∈ Set.range ι → Even (finrank k E) := by
  let _ : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let K := FiniteField.Extension k (ringChar k) 2
  let j : K →ₐ[k] Alg k := IsAlgClosed.lift
  obtain ⟨a,primitive⟩ := Field.exists_primitive_element_of_finite_bot k K
  refine ⟨j a,?_⟩
  intro E _ _ _ ι mem
  have full : (⊤ : IntermediateField k K) ≤ ι.fieldRange.comap j := by
    rw [←primitive]
    exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (show j a ∈ ι.fieldRange from mem))
  have inside : j.fieldRange ≤ ι.fieldRange := by
    rintro _ ⟨x,rfl⟩
    exact full (show x ∈ (⊤ : IntermediateField k K) from trivial)
  have divides := IntermediateField.finrank_dvd_of_le_right inside
  rw [←j.equivFieldRange.toLinearEquiv.finrank_eq,←ι.equivFieldRange.toLinearEquiv.finrank_eq] at divides
  change finrank k (FiniteField.Extension k (ringChar k) 2) ∣ finrank k E at divides
  rw [FiniteField.finrank_extension] at divides
  obtain ⟨m,hm⟩ := divides
  exact ⟨m,by omega⟩

/-- Restricting to a single geometric head contributes at most one copy
of a frequency moment on an embedded extension. -/
theorem moment_onOneParameter {k E : Type} [Field k] [Field E] [Fintype E] [Algebra k E]
    (ι : E →ₐ[k] Alg k) {n : ℕ} (V : Set (Vec (Alg k) (1+n))) (α : Alg k)
    (head : ∀ z∈V,front (n:=n) z 0=α) (f : Vec E (1+n) → ℝ) (pos : ∀ z,0≤f z)
    (C : ℝ) (nc : 0≤C) (bound : ∀ u : Vec E 1,∑ w : Vec E n,f (Fin.append u w)≤C) :
    ∑ z : Vec E (1+n),V.indicator (fun _ ↦ f z) (extendVec ι.toRingHom z)≤C := by
  let G := Finset.univ.filter (fun u : Vec E 1 ↦ ι (u 0)=α)
  have count : G.card≤1 := Finset.card_le_one.mpr (by
    intro u hu v hv
    apply funext
    intro i
    have unique : i=0 := Subsingleton.elim _ _
    rw [unique]
    exact ι.injective (((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm))
  have positive (g : Vec E 1) : (∑ w : Vec E n,V.indicator (fun _ ↦ f (Fin.append g w))
      (extendVec ι.toRingHom (Fin.append g w))) ≤ if g∈G then C else 0 := by
    by_cases hg : g∈G
    · rw [ite_eq_left hg]
      refine (Finset.sum_le_sum fun w _ ↦ ?_).trans (bound g)
      by_cases on : extendVec ι.toRingHom (Fin.append g w)∈V
      · exact (Set.indicator_of_mem on _).le
      · rw [Set.indicator_of_notMem on];exact pos _
    · rw [ite_eq_right hg]
      apply le_of_eq (Finset.sum_eq_zero fun w _ ↦ Set.indicator_of_notMem (fun on ↦ ?_) _)
      apply hg
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      exact (congrArg ι (Fin.append_left g w 0)).symm.trans (head _ on)
  rw [←(Fin.appendEquiv (α:=E) 1 n).sum_comp,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun u _ ↦ positive u).trans ?_
  rw [←Finset.sum_filter]
  simpa [G] using (mul_le_mul_of_nonneg_right (by exact_mod_cast count : (G.card:ℝ)≤1) nc)

theorem detectTopWeight_onQuadraticParameter (H : EtaleData) (detect : Claim.detectTopWeight H)
    (b : ℕ) : ∃ b' : ℕ, ∀ (k : Type) [Field k] [Fintype k], ∃ α : Alg k,
    ∀ (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ) (a : ℤ)
      (V : Set (Vec (Alg k) p)) (s : Fin p), ringChar k ≠ 2 → ψ ≠ 1 →
      A.bounded b → A.definedOver → complexity V b → (∀ z ∈ V, z s = α) →
      (∀ z ∈ V, ∀ j > i, H.rank A ψ z j = 0) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
        (ι : E →ₐ[k] Alg k), Even (finrank k E) →
        ∑ z : Vec E p, V.indicator (fun _ ↦ ‖extensionSum A ι ψ z‖^4) (extendVec ι.toRingHom z)
          ≤ C * residueSize E ^ a) →
      let S := {z | z ∈ V ∧ H.weightRank A ψ z i (i : ℤ) ≠ 0}
      dimAtMost S (a-2*i) ∧ complexity S b' := by
  obtain ⟨b',h⟩ := detect b
  refine ⟨b',?_⟩
  intro k _ _
  obtain ⟨α,degree⟩ := exists_quadraticParameter k
  refine ⟨α,?_⟩
  intro p n A ψ i a V s odd nt bounded desc size marked cutoff moment
  obtain ⟨C,positive,bound⟩ := moment
  apply h k p n A ψ i a odd nt bounded desc V size cutoff
  refine ⟨C,?_⟩
  intro E _ _ _ _ ι
  by_cases even : Even (finrank k E)
  · exact bound E ι even
  have empty (z : Vec E p) : extendVec ι.toRingHom z ∉ V :=
    fun on ↦ even (degree E ι ⟨z s,marked _ on⟩)
  simp only [Set.indicator_of_notMem (empty _),Finset.sum_const_zero]
  exact mul_nonneg positive (zpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
