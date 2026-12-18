/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FixedPrime
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import Mathlib.Tactic

/-! Keep one coordinate fixed and shear every other column. -/
@[expose] public noncomputable section
open NumberField Module
open scoped Classical
namespace DimensionGrowth.SharpBox
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def squares (S : Set (Vec K m)) (c : ℝ) : Prop :=
  ∀ f : Vec K m ≃ₗ[K] Vec K m, ∀ B ≥ (1:ℝ),
    CardBound ((f '' S) ∩ integralBox K m B) (c*B^(m-2))

def sides (J : Finset (Fin m)) (U : ℝ) (T : Vec ℝ m) : Vec ℝ m :=
  fun i ↦ if i ∈ J then U else T i

theorem sidesProd (J : Finset (Fin m)) (card : J.card = 3) (U : ℝ) (T : Vec ℝ m) :
    ∏ i, sides J U T i = U^3 * ∏ i ∈ Jᶜ, T i := by
  rw [←J.prod_mul_prod_compl]
  congr 1
  · convert Finset.prod_congr (s₁:=J) (s₂:=J) (f:=sides J U T)
      (g:=fun _ ↦ U) rfl (fun i h ↦ ite_eq_left h) using 1
    rw [Finset.prod_const,card]
  · exact Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_compl.mp hi)

omit [NumberField K] in
theorem pullBound (e : Vec K m ≃ₗ[K] Vec K m) (S : Set (Vec K m)) {C : ℝ}
    (b : CardBound S C) : CardBound (e ⁻¹' S) C := by
  refine ⟨b.1.preimage e.injective.injOn,?_⟩
  rw [Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]
  exact b.2

theorem unitCount (P : Scales K) (S : Set (Vec K m)) (e : Vec K m ≃ₗ[K] Vec K m)
    (W : Vec ℝ m) (j : Fin m) {U c : ℝ} (hu : 1 ≤ U)
    (lo : ∀ i, U ≤ W i) (pivot : W j = U) (box : squares S c) (hc : 0 < c) :
    CardBound {x ∈ (e '' S) ∩ rectBox W | ¬ P.bad (x j)}
      ((∏ i, P.M*(W i/U))*(c*(P.D*U)^(m-2))) := by
  choose s ns V size cover using fun i ↦ P.compress (W i) U hu (lo i)
  let A := (i : Fin m) → ↥(V i)
  let f (v : A) := rectangularShearEquiv j (fun i ↦ (s i)⁻¹)
    (fun i ↦ (v i).val / s i) (fun i ↦ inv_ne_zero (ns i))
  let target (v : A) := f v ⁻¹' (((e.trans (f v)) '' S) ∩ integralBox K m (P.D*U))
  have du := one_le_mul_of_one_le_of_one_le P.oneD hu
  have each (v : A) : CardBound (target v) (c*(P.D*U)^(m-2)) :=
    pullBound (f v) _ (box _ _ du)
  have hits : ∀ x ∈ {x ∈ (e '' S) ∩ rectBox W | ¬ P.bad (x j)}, ∃ v, x ∈ target v := by
    rintro x ⟨⟨⟨y,hy,eq⟩,xs⟩,good⟩
    have rz : integralWidth (x j) U := pivot ▸ xs j
    choose a inside bound using fun i ↦ cover i (x i) (x j) (xs i) rz good
    let v : A := fun i ↦ ⟨a i,inside i⟩
    have bw (i) : integralWidth (f v x i) (P.D*U) := by
      by_cases ij : i = j
      · subst i
        simp only [f,rectangularShearEquiv_apply,ite_true]
        exact ⟨rz.1,fun w ↦ (rz.2 w).trans (le_mul_of_one_le_left (zero_le_one.trans hu) P.oneD)⟩
      · have eqn : f v x i = s i*x i-a i*x j := by
          simp only [f,rectangularShearEquiv_apply,ite_eq_right ij,v]
          field_simp [ns i]
        exact eqn.symm ▸ bound i
    exact ⟨v, ⟨y,hy,congrArg (f v) eq⟩,fun i ↦ (bw i).1,fun i ↦ (bw i).2⟩
  have result := cardBound_of_finite_cover _ target hits each
  simp only [A,Fintype.card_pi,Fintype.card_coe,Nat.cast_prod] at result
  have dp := zero_lt_one.trans_le du
  exact result.weaken (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ size i)) (by positivity))

theorem budget {U M D c : ℝ} (hu : 1 ≤ U) (hm : 3 ≤ m) (J : Finset (Fin m))
    (card : J.card = 3) (T : Vec ℝ m) :
    (∏ i, M*(sides J U T i/U))*(c*(D*U)^(m-2)) =
    (M^m*c*D^(m-2))*U*(∏ i ∈ Jᶜ, T i) := by
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,sidesProd J card,
    Fin.prod_const, Fin.prod_const, mul_pow]
  have up := (zero_lt_one.trans_le hu).ne'
  have split : U^m = U^(m-2)*U^2 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [split]
  field_simp

end DimensionGrowth.SharpBox
