/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantBinaryPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.InvariantBinaryCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.InvariantSmoothFibreCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from InvariantRankTwo. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane

theorem smallFibres (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η e : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A → invariantSection F H E → shortFree F B →
      D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      relMinimum D 1 * relMinimum D 2 ≤ A*B^(1-η) →
      S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, CardBound {z ∈ S | D.mkQ z = D.mkQ x} (e*B^(η/2))) →
      CardBound S (C*B^((n:ℝ)-2)) := by
  classical
  obtain ⟨c,pc,images⟩ := twoShortDirections_quotientImages lattice flag K n hn A (η/2) hA (by positivity)
  obtain ⟨k,hk,minima⟩ := lattice K n
  have pk := zero_lt_one.trans_le hk
  have pa := zero_lt_one.trans_le hA
  refine ⟨c*(k*A)*e,by positivity,?_⟩
  intro F H E D B S cubic big coeff inv free sub rank prod strict on fibres
  have bp : 0 < B := by linarith
  have imageBound := (images F H E D B cubic big coeff inv free sub rank prod).subset (Set.image_mono on)
  let I := D.mkQ '' S
  let piece (q : I) := {z ∈ S | D.mkQ z = q.val}
  have total : CardBound S ((c*planeHeight D*B^((n:ℝ)-3+η/2))*(e*B^(η/2))) := by
    refine cardBound_of_set_cover imageBound S piece (fun z hz ↦
      ⟨⟨D.mkQ z,Set.mem_image_of_mem D.mkQ hz⟩,hz,rfl⟩) (by positivity) ?_
    rintro ⟨_,x,hx,rfl⟩
    exact fibres x hx
  have height := (minima D).1
  rw [rank] at height
  simp [Fin.prod_univ_succ] at height
  have bound : planeHeight D ≤ (k*A)*B^(1-η) := height.trans
    ((mul_le_mul_of_nonneg_left strict pk.le).trans_eq (mul_assoc ..).symm)
  apply total.weaken
  calc
    _ ≤ (c*((k*A)*B^(1-η))*B^((n:ℝ)-3+η/2))*(e*B^(η/2)) := by gcongr
    _ = (c*(k*A)*e)*(B^(1-η)*B^((n:ℝ)-3+η/2)*B^(η/2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add bp,← Real.rpow_add bp]
      congr 2
      ring

theorem sqrtFibres (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η e : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A → invariantSection F H E → shortFree F B →
      D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      Real.sqrt (relMinimum D 1)*relMinimum D 2 ≤ A*B^(1/2-η) →
      S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, CardBound {z ∈ S | D.mkQ z = D.mkQ x} (e*Real.sqrt (B/relMinimum D 1)*B^(η/2))) →
      CardBound S (C*B^((n:ℝ)-2)) := by
  classical
  obtain ⟨c,pc,images⟩ := twoShortDirections_quotientImages lattice flag K n hn A (η/2) hA (by positivity)
  obtain ⟨k,hk,minima⟩ := lattice K n
  have pk := zero_lt_one.trans_le hk
  have pa := zero_lt_one.trans_le hA
  refine ⟨c*(k*A)*e,by positivity,?_⟩
  intro F H E D B S cubic big coeff inv free sub rank prod short on fibres
  have bp : 0 < B := by linarith
  let p := relMinimum D 1
  let q := relMinimum D 2
  have hp : 1 ≤ p := relMinimum_one_le D (by decide) (by omega)
  have pp := zero_lt_one.trans_le hp
  have qp : 0 < q := zero_lt_one.trans_le (relMinimum_one_le D (by decide) (rank.ge))
  have imageBound := (images F H E D B cubic big coeff inv free sub rank prod).subset (Set.image_mono on)
  let I := D.mkQ '' S
  let piece (y : I) := {z ∈ S | D.mkQ z = y.val}
  have total : CardBound S ((c*planeHeight D*B^((n:ℝ)-3+η/2))*(e*Real.sqrt (B/p)*B^(η/2))) := by
    refine cardBound_of_set_cover imageBound S piece (fun z hz ↦
      ⟨⟨D.mkQ z,Set.mem_image_of_mem D.mkQ hz⟩,hz,rfl⟩) (by positivity) ?_
    rintro ⟨_,x,hx,rfl⟩
    exact fibres x hx
  have height := (minima D).1
  rw [rank] at height
  simp only [Fin.prod_univ_two] at height
  change planeHeight D ≤ k*(p*q) at height
  have product : planeHeight D*Real.sqrt (B/p) ≤ (k*A)*B^(1-η) := calc
    _ ≤ (k*(p*q))*Real.sqrt (B/p) := mul_le_mul_of_nonneg_right height (Real.sqrt_nonneg _)
    _ = k*Real.sqrt B*(Real.sqrt p*q) := by
      rw [Real.sqrt_div bp.le]
      field_simp [(Real.sqrt_pos.mpr pp).ne']
      nlinarith [Real.mul_self_sqrt pp.le]
    _ ≤ k*Real.sqrt B*(A*B^(1/2-η)) := mul_le_mul_of_nonneg_left short (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,show (1:ℝ)-η = 1/2+(1/2-η) by ring,Real.rpow_add bp]
      ring
  apply total.weaken
  calc
    _ = c*e*(planeHeight D*Real.sqrt (B/p))*(B^((n:ℝ)-3+η/2)*B^(η/2)) := by ring
    _ ≤ c*e*((k*A)*B^(1-η))*(B^((n:ℝ)-3+η/2)*B^(η/2)) := by gcongr
    _ = (c*(k*A)*e)*(B^((n:ℝ)-3+η/2)*B^(η/2)*B^(1-η)) := by ring
    _ = _ := by
      rw [← Real.rpow_add bp,← Real.rpow_add bp]
      congr 2
      ring

end DimensionGrowth.SharpPlane
