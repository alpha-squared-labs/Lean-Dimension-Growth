/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameCofactors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Mixed cubic polars with a separate integral width for each of the
three directions. Repeated directions are allowed. -/

@[expose] public noncomputable section
open MvPolynomial Module NumberField Matrix
namespace DimensionGrowth

def cubicMixedPolar {k : Type} [Field k] {n : ℕ} (F : Poly k n) (x y z : Vec k n) : k :=
  eval 0 (polar (polar (polar F x) y) z)

private theorem polar_scaledAxis {k : Type} [Field k] {n : ℕ} (F : Poly k n) (t : k) (i : Fin n) :
    polar F (t • Pi.single i (1:k)) = t • pderiv i F := by
  classical
  simp [polar, Pi.single_apply, Pi.smul_apply, ite_smul, mul_ite, eq_comm]

/-- Each maximal minor gives the same nonzero mixed partial, scaled by
the cube of the minor. The identity includes vanishing minors. -/
theorem cubicMixedPolar_frameMinor {k : Type} [Field k] {n s : ℕ}
    (A : Matrix (Fin s) (Fin n) k) (G : Poly k s) (c : Fin s → Fin n) (i j l : Fin s) :
    cubicMixedPolar (linearPullback A.mulVecLin G) (frameCofactorLift A c i)
      (frameCofactorLift A c j) (frameCofactorLift A c l) =
      (rowMinor A c)^3 * (pderiv l (pderiv j (pderiv i G))).coeff 0 := by
  simp only [cubicMixedPolar, polar_linearPullback, eval_linearPullback, map_zero, frameCofactorLift_image]
  simp only [polar_scaledAxis, smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C]
  rw [eval_zero, constantCoeff_eq]
  ring

/-- The coefficient indexed by the three axes occurs in their mixed
derivative with its positive multiplicity, also on the diagonals. -/
theorem cubicMixedPartial_ne_zero {k : Type} [Field k] [CharZero k] {s : ℕ} (G : Poly k s) (i j l : Fin s)
    (nz : G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1) ≠ 0) :
    (pderiv l (pderiv j (pderiv i G))).coeff 0 ≠ 0 := by
  simp only [coeff_pderiv, zero_add]
  have nonzero (b : Fin s →₀ ℕ) (p : Fin s) : (b p : k) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (b p)
  apply mul_ne_zero _ (nonzero _ _)
  apply mul_ne_zero _ (nonzero _ _)
  apply mul_ne_zero _ (nonzero _ _)
  convert nz using 2
  abel

private theorem polar_homogeneous {k : Type} [Field k] {n d : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous (d+1)) (x : Vec k n) : (polar F x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i F).IsHomogeneous d from hom.pderiv).C_mul _

private theorem polar_coefficient_house {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (x : Vec K n) {H R : ℝ} (hH : 0 ≤ H) (small : F.totalDegree ≤ 3)
    (coeff : ∀ a ∈ F.support, HouseBound (F.coeff a) H) (box : ∀ i, HouseBound (x i) R)
    (a : Fin n →₀ ℕ) : HouseBound ((polar F x).coeff a) ((3*(n:ℝ))*H*R) := by
  classical
  have deriv (i) : HouseBound ((pderiv i F).coeff a) (H*3) := by
    by_cases hz : (pderiv i F).coeff a = 0
    · rw [hz]
      exact ⟨isIntegral_zero,fun v ↦ by rw [map_zero]; positivity⟩
    rw [coeff_pderiv] at hz ⊢
    have on := mem_support_iff.mpr (left_ne_zero_of_mul hz)
    have degree := (le_degreeOf_of_mem_support i on).trans ((degreeOf_le_totalDegree F i).trans small)
    have index : a i + 1 ≤ 3 := by simpa using degree
    have natBound := (HouseBound.natCast (K := K) (a i+1)).mono (by exact_mod_cast index : ((a i+1:ℕ):ℝ) ≤ 3)
    simpa only [Nat.cast_add,Nat.cast_one] using (coeff _ on).mul natBound
  have sum := HouseBound.sum_const Finset.univ (fun i _ ↦ (box i).mul (deriv i))
  simp only [polar, coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at sum ⊢
  convert sum using 1
  ring

/-- One fixed constant works for all three boxes and every cubic equation,
with a linear cost in each of the four relative widths. -/
theorem cubicMixedPolar_width (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n), F.IsHomogeneous 3 → ∀ E U V W : ℝ,
      0 ≤ E → 0 ≤ U → 0 ≤ V → 0 ≤ W → largeCoefficients F E → ∀ x y z : Vec K n,
      x ∈ integralBox K n U → y ∈ integralBox K n V → z ∈ integralBox K n W →
        integralWidth (cubicMixedPolar F x y z) (C * E * U * V * W) := by
  let r := finrank ℚ K
  let c := 3*(n:ℝ)
  refine ⟨max 1 ((c^3)^r), le_max_left .., ?_⟩
  intro F hom E U V W hE hU hV hW coefficients x y z hx hy hz
  let root (T : ℝ) := T^((r:ℝ)⁻¹)
  have power (T : ℝ) (hT : 0 ≤ T) : (root T)^r = T := Real.rpow_inv_natCast_pow hT finrank_pos.ne'
  have vector {v : Vec K n} {T : ℝ} (hT : 0 ≤ T) (h : v ∈ integralBox K n T) (i) :
      HouseBound (v i) (root T) := houseBound_of_relativeWidth hT ⟨h.1 i, h.2 i⟩
  have first := polar_coefficient_house F x (Real.rpow_nonneg hE _) hom.totalDegree_le
    (fun a ha ↦ houseBound_of_relativeWidth hE (coefficients a ha)) (vector hU hx)
  have qhom : (polar F x).IsHomogeneous 2 := polar_homogeneous hom x
  have second := polar_coefficient_house (polar F x) y (by positivity)
    (qhom.totalDegree_le.trans (by decide)) (fun a _ ↦ first a) (vector hV hy)
  have lhom : (polar (polar F x) y).IsHomogeneous 1 := polar_homogeneous qhom y
  have third := polar_coefficient_house _ z (by positivity)
    (lhom.totalDegree_le.trans (by decide)) (fun a _ ↦ second a) (vector hW hz) 0
  have size : HouseBound (cubicMixedPolar F x y z) (c^3*root E*root U*root V*root W) := by
    rw [cubicMixedPolar,eval_zero,constantCoeff_eq]
    convert third using 1
    dsimp only [c,root,r]
    ring
  have bound := size.relativeWidth
  rw [mul_pow, mul_pow, mul_pow, mul_pow, power E hE, power U hU, power V hV, power W hW] at bound
  refine ⟨bound.1,fun place ↦ (bound.2 place).trans ?_⟩
  gcongr
  exact le_max_right ..

end DimensionGrowth
