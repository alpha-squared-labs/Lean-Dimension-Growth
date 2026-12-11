/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.InvariantResidualHeight

/-! Counting the original quotient images of a second hyperplane
whose trace is contained in the cubic, using the residual quadric. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- An actual cubic point outside the fixed tangent hyperplane supplies a
residual quadric with nonvanishing, translation-invariant trace. DIVFLAG
then counts the actual open images, uniformly in the point and the
second hyperplane even when the cubic vanishes identically on its trace. -/
theorem rankZero_residualHyperplane_images (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a b x z : Vec K n) (B : ℝ), F.IsHomogeneous 3 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H → x ∈ zeroBox F B → z ∈ zeroBox F B →
      x ∉ H → z-x ∈ D → z-x ∉ vertex F → polar F (z-x) = linForm a * linForm b →
      (∀ v ∈ D, b ⬝ᵥ v = 0) →
      let J := LinearMap.ker (dotProductEquiv K _ b)
      (∀ v ∈ J ⊓ H, eval v F = 0) → (∃ p ∈ J ⊓ H, eval p (polar F x) ≠ 0) →
      (∀ v ∈ D, ∃ l : Vec K n, polar F v = linForm a * linForm l ∧ ∀ w ∈ J ⊓ H, l ⬝ᵥ w = 0) →
      CardBound (D.mkQ '' {v | v ∈ J ∧ v ∉ H ∧ v ∈ zeroBox F B})
        (C * planeHeight D * B^((n:ℝ)-4+η)) := by
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  obtain ⟨h,ph,height⟩ := traceResidualQuadric_height K n hn
  obtain ⟨k,pk,normal⟩ := cubicPolarFactor_normalHeight K n hn
  obtain ⟨_,_,actual⟩ := rankZero_actualDifference_hyperplane K n hn
  let M := max A (max (A*2+3) (h*(k*R)*A^2))
  have aM : A ≤ M := le_max_left ..
  have eM : A*2+3 ≤ M := (le_max_left ..).trans (le_max_right ..)
  have cM : h*(k*R)*A^2 ≤ M := (le_max_right ..).trans (le_max_right ..)
  have mpos := hA.trans aM
  obtain ⟨C,hC,count⟩ := rankZero_secondEquation_images lattice flag K n 2 hn M η mpos hη
  refine ⟨C,hC,?_⟩
  intro F H E D a b x z B cubic big coeff inv sub rank prod ker orig dest off diff nv factor radical J van trace residual
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have a0 := zero_le_one.trans hA
  have r0 := zero_le_one.trans oneR
  have m0 := zero_le_one.trans mpos
  have f0 : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have na : a ≠ 0 := by
    intro zero
    apply off
    rw [← ker,zero,map_zero,LinearMap.ker_zero]
    exact Submodule.mem_top
  have nb := normal F a (z-x) (R*B) cubic na ⟨_,factor⟩ nv
    (one_le_mul_of_one_le_of_one_le oneR unit) (integralDifference_mem bp.le dest.1 orig.1)
  have ab : Height.mulHeight a ≤ (k*R)*coeffHeight F*B := nb.trans_eq (by ring)
  let Q := traceResidualQuadric F a x
  have qheight : coeffHeight Q ≤ M*B^M := calc
    _ ≤ h*coeffHeight F*Height.mulHeight a*B^2 := height F a x B cubic na unit orig.1
    _ ≤ h*coeffHeight F*((k*R)*coeffHeight F*B)*B^2 := by gcongr
    _ = (h*(k*R))*(coeffHeight F)^2*B^3 := by ring
    _ ≤ (h*(k*R))*(A*B^A)^2*B^3 := by gcongr
    _ = (h*(k*R)*A^2)*B^(A*2+3) := by
      rw [Real.rpow_add bp (A*2) 3,show B^(A*2) = (B^A)^2 from Real.rpow_mul_natCast bp.le A 2,
        show B^(3:ℝ) = B^(3:ℕ) from Real.rpow_natCast B 3]
      ring
    _ ≤ M*B^M := mul_le_mul cM (Real.rpow_le_rpow_of_exponent_le unit eM)
      (Real.rpow_nonneg bp.le _) m0
  have geom := actual F H D a b x z B cubic unit ker (sub.trans inv.2.1) orig dest off diff nv factor radical
  obtain ⟨zero,proper,constant⟩ := traceResidualQuadric_flag cubic a x H J D ker
    (le_inf geom.2.1 (sub.trans inv.2.1)) geom.2.2.2.1 off orig.2 van trace residual
  have f := coeff.trans (mul_le_mul aM (Real.rpow_le_rpow_of_exponent_le unit aM) (Real.rpow_nonneg bp.le _) m0)
  have images := count F H E D a b x z Q B cubic big f inv sub rank
    (prod.trans (mul_le_mul_of_nonneg_right aM bp.le)) ker orig dest off diff nv factor radical
    (traceResidualQuadric_homogeneous cubic a x) qheight proper constant
  apply images.subset (Set.image_mono ?_)
  rintro v ⟨inJ,out,box⟩
  exact ⟨inJ,out,box.1,zero v inJ out box.2⟩

end DimensionGrowth
