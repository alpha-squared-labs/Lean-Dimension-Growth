/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveBudget
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.CurveCountingInput
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic

/-! The affine curve bound on the higher-degree components in the strong coefficient-height cutoff.
The constant is uniform in the number of components and their degrees.
The same estimate with cutoff degree two applies in an exceptional class. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators Classical
namespace DimensionGrowth

/-- If the component degrees sum to at most D, their contribution above
degree m costs O((D² + m D T^(1/m)) log(3T)^κ) in the given affine chart. -/
theorem CurveCountingInput.affineCurveFamily_degreeBudget (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K] :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ T ≥ (2:ℝ), ∀ (m r : ℕ), 2 ≤ m →
      ∀ (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      ∀ D : ℝ, (∑ i, (δ i:ℝ)) ≤ D →
      CardBound {x ∈ integralBox K 3 T | ∃ i, m ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
        (C*(D^2 + m*D*T^(1/(m:ℝ)))*(Real.log (3*T))^κ) := by
  obtain ⟨C,κ,hC,bounds⟩ := curvesIn.affine K 3 (by decide)
  refine ⟨C,κ,hC,?_⟩
  intro T hT m r hm I δ prime degree D budget
  have pos : 0 < T := by linarith
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have large : 0 ≤ D := (Finset.sum_nonneg (fun i _ ↦ Nat.cast_nonneg (δ i))).trans budget
  have logpos := Real.log_nonneg (by linarith : 1 ≤ 3*T)
  let A := C*(D+m*T^(1/(m:ℝ)))*(Real.log (3*T))^κ
  have nn : 0 ≤ A := by dsimp [A]; positivity
  let S (i : Fin r) := {x ∈ integralBox K 3 T | m ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have each (i : Fin r) : CardBound (S i) (A*(δ i)) := by
    by_cases hit : m ≤ δ i
    · let d : ℝ := δ i
      have hd : (m:ℝ) ≤ d := Nat.cast_le.mpr hit
      have dD : d ≤ D := (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (δ j)) (Finset.mem_univ i)).trans budget
      have single := bounds (I i) (δ i) T (prime i) (degree i) hT (hm.trans hit)
      have interp : d*T^(1/d) ≤ D+m*T^(1/(m:ℝ)) :=
        (curve_degreeFactor pos mp hd 1).trans (add_le_add dD le_rfl)
      refine (CardBound.subset single (show S i ⊆ _ from fun x hx ↦ ⟨hx.1,hx.2.2⟩)).weaken ?_
      calc
        _ = (C*d)*(d*T^(1/d))*(Real.log (3*T))^κ := by dsimp [d]; ring
        _ ≤ (C*d)*(D+m*T^(1/(m:ℝ)))*(Real.log (3*T))^κ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left interp (mul_nonneg hC.le (Nat.cast_nonneg _)))
          (pow_nonneg logpos _)
        _ = _ := by dsimp [A,d]; ring
    · have empty : S i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hit hx.2.1
      rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  have sub : {x ∈ integralBox K 3 T | ∃ i, m ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)} ⊆ ⋃ i, S i := by
    rintro x ⟨wx,i,hi,van⟩
    exact Set.mem_iUnion.mpr ⟨i,wx,hi,van⟩
  have finite := Set.finite_iUnion fun i ↦ (each i).1
  refine ⟨finite.subset sub,?_⟩
  calc
    _ ≤ ∑ i, ((S i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype S)
    _ ≤ ∑ i, A*(δ i) := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ ≤ A*D := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left budget nn
    _ = _ := by dsimp [A]; ring

abbrev affineCurveFamily_degreeBudget (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).affineCurveFamily_degreeBudget

end DimensionGrowth
