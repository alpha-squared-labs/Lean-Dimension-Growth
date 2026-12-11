/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

/-! The image box and the fibre count for a quotient by short vertex
directions in the short vertex quotient bound, in the original number-field coordinates. -/

public noncomputable section
open Module Matrix
open scoped Matrix
namespace DimensionGrowth

/-- Short integral normals give quotient coordinates. The product of their
relative width factors is at most a constant times the kernel's Plücker height. -/
theorem shortVertexImageWidths (K : Type) [Field K] [NumberField K] (n m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ U : Submodule K (Vec K n), finrank K (coordinateAnnihilator U) = m →
      ∃ (P : Vec K n →ₗ[K] Vec K m) (w : Vec ℝ m),
        Function.Surjective P ∧ LinearMap.ker P = U ∧ (∀ i, 1 ≤ w i) ∧
        (∏ i, w i) ≤ C * planeHeight U ∧ ∀ B : ℝ, 1 ≤ B →
          Set.MapsTo P (integralBox K n B) (rectBox fun i ↦ w i * B) := by
  classical
  obtain ⟨E, hE, minima⟩ := latticeMinima K n
  let D := max 1 (2 * (n : ℝ)^finrank ℚ K)
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨D^m * E, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hE, ?_⟩
  intro U rank
  subst m
  let N := coordinateAnnihilator U
  obtain ⟨b, bounded⟩ := relativeMinimumBasis N
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let μ (i : Fin (finrank K N)) := relMinimum N (i.val + 1)
  have independent : LinearIndependent K A.row := b.linearIndependent.map' N.subtype N.ker_subtype
  have spanning : Submodule.span K (Set.range A.row) = N := subspaceBasis_span b
  have unit (i) : 1 ≤ μ i := relMinimum_one_le N (by omega) i.isLt
  refine ⟨A.mulVecLin, fun i ↦ D * μ i, independent.mulVec_surjective, ?_,
    fun i ↦ one_le_mul_of_one_le_of_one_le hD (unit i), ?_, ?_⟩
  · rw [← coordinateAnnihilator_frame A, spanning]
    exact coordinateAnnihilator_involutive U
  · have bound := (minima N).2.1
    rw [coordinateAnnihilator_height U] at bound
    calc
      _ = D^finrank K N * ∏ i, μ i := by rw [Finset.prod_mul_distrib, Fin.prod_const]
      _ ≤ D^finrank K N * (E * planeHeight U) := mul_le_mul_of_nonneg_left bound
        (pow_nonneg (zero_le_one.trans hD) _)
      _ = _ := (mul_assoc ..).symm
  · intro B hB x hx i
    have pos := zero_le_one.trans (unit i)
    have h := integralDot_width (by positivity : 0 ≤ 2 * μ i) (zero_le_one.trans hB) (bounded i) hx
    refine ⟨h.1, fun v ↦ (h.2 v).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hB)
    calc
      _ = (2 * (n : ℝ)^finrank ℚ K) * μ i := by ring
      _ ≤ D * μ i := mul_le_mul_of_nonneg_right (le_max_right ..) pos

/-- A bound for the last relative minimum gives both a polynomial height
for the kernel and the reciprocal height factor in every original fibre. -/
theorem shortVertexFibreBounds (K : Type) [Field K] [NumberField K] (n a : ℕ) (A : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ U : Submodule K (Vec K n), finrank K U = a →
      ∀ B : ℝ, 1 ≤ B → relMinimum U a ≤ A * B →
        planeHeight U ≤ C * B^a ∧ ∀ x : Vec K n,
          CardBound (translateSet U x ∩ integralBox K n B) (C * B^a / planeHeight U) := by
  obtain ⟨E, hE, minima⟩ := latticeMinima K n
  let M := max 1 A
  have hM : 1 ≤ M := le_max_left ..
  have epos := zero_lt_one.trans_le hE
  refine ⟨E^2 * M^a, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) (one_le_pow₀ hM), ?_⟩
  intro U rank
  subst a
  intro B hB last
  let r := finrank K U
  let μ (i : Fin r) := relMinimum U (i.val + 1)
  let P := ∏ i, μ i
  have positive (i) : 0 < μ i := zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
  have ppos : 0 < P := Finset.prod_pos fun i _ ↦ positive i
  have jpos : 0 < planeHeight U := Height.mulHeight_pos _
  have bpos := zero_lt_one.trans_le hB
  have above (i : Fin r) : μ i ≤ M * B := ((relMinimum_mono U i.isLt le_rfl).trans last).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) bpos.le)
  have height : planeHeight U ≤ E * P := (minima U).1
  have pbound : P ≤ (M*B)^r := (Finset.prod_le_prod₀ (fun i _ ↦ (positive i).le)
    (fun i _ ↦ above i)).trans_eq (Fin.prod_const ..)
  constructor
  · calc
      _ ≤ E * (M*B)^r := height.trans (mul_le_mul_of_nonneg_left pbound epos.le)
      _ ≤ E^2 * M^r * B^r := by
        rw [mul_pow, ← mul_assoc]
        gcongr
        simpa only [pow_one] using (pow_le_pow_right₀ hE (by decide : 1 ≤ 2))
  · intro x
    apply ((minima U).2.2 x B hB).weaken
    have side (i : Fin r) : max 1 (B / μ i) ≤ M*B / μ i := max_le
      ((one_le_div (positive i)).mpr (above i))
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left bpos.le hM) (positive i).le)
    calc
      _ ≤ E * ∏ i, (M*B / μ i) := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left ..)) (fun i _ ↦ side i)) epos.le
      _ = E * ((M*B)^r / P) := by rw [Finset.prod_div_distrib, Fin.prod_const]
      _ ≤ E^2 * M^r * B^r / planeHeight U := by
        rw [← mul_div_assoc, div_le_div_iff₀ ppos jpos]
        calc
          _ ≤ (E*(M*B)^r) * (E*P) := mul_le_mul_of_nonneg_left height (by positivity)
          _ = _ := by rw [mul_pow]; ring

end DimensionGrowth
