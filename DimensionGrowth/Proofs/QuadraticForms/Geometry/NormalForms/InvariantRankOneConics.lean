/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.CurveCountingInput
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantBinaryPolars
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveBudget
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! The published affine curve estimate on a binary fibre. Smoothness
is tested with the full ternary determinant, including parabolas. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

def scaleBinaryCoordinates {k : Type} [Field k] (s : k) (q : Vec k 6) : Vec k 6 :=
  ![q 0,q 1,q 2,s*q 3,s*q 4,s^2*q 5]

theorem scaleBinaryCoordinates_value {k : Type} [Field k] (s : k) (q : Vec k 6) (x y : k) :
    affineBinaryValue (scaleBinaryCoordinates s q) (s*x) (s*y) = s^2*affineBinaryValue q x y := by
  simp [scaleBinaryCoordinates,affineBinaryValue]; ring

theorem scaleBinaryCoordinates_level {k : Type} [Field k] (s : k) (q : Vec k 6) :
    binaryCriticalLevel (scaleBinaryCoordinates s q) = s^2*binaryCriticalLevel q := by
  simp [scaleBinaryCoordinates,binaryCriticalLevel,affineBinaryDiscriminant]; ring

/-- The affine conic estimate in the actual two affine coordinates. A nonzero critical numerator
makes the projective closure a smooth conic even when the quadratic part at infinity has rank one.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). -/
theorem smoothBinaryConic_affineCount_of_curves (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ (q : Vec K 6) (T : ℝ), 2 ≤ T → binaryCriticalLevel q ≠ 0 →
      CardBound (zeroBox (affineBinaryPolynomial q) T) (C*Real.sqrt T*T^η) := by
  obtain ⟨c,κ,pc,curves⟩ := curvesIn.affine K 2 (by decide)
  obtain ⟨l,pl,logs⟩ := logPower_height_bound κ hη
  refine ⟨4*c*l,by positivity,?_⟩
  intro q T big level
  let P : Poly K 3 := C (q 0)*(X 0*X 0)+C (q 1)*(X 0*X 1)+C (q 2)*(X 1*X 1)+
    C (q 3)*(X 0*X 2)+C (q 4)*(X 1*X 2)+C (q 5)*(X 2*X 2)
  let M : Matrix (Fin 3) (Fin 3) K := !![2*q 0,q 1,q 3; q 1,2*q 2,q 4; q 3,q 4,2*q 5]
  have det : M.det ≠ 0 := by
    rw [show M.det = -2*binaryCriticalLevel q by
      simp [M,binaryCriticalLevel,affineBinaryDiscriminant,Matrix.det_fin_three]; ring]
    exact mul_ne_zero (by norm_num) level
  have one (a : K) (i j : Fin 3) : (C a*(X i*X j) : Poly K 3).IsHomogeneous 2 :=
    ((isHomogeneous_X K i).mul (isHomogeneous_X K j)).C_mul _
  have hom : P.IsHomogeneous 2 :=
    (((((one _ _ _).add (one _ _ _)).add (one _ _ _)).add (one _ _ _)).add (one _ _ _)).add (one _ _ _)
  have sm (z : Vec K 3) (hz : z ∈ singularCone P) : z = 0 := by
    have zero : M *ᵥ z = 0 := by
      funext i
      have deriv := hz.2 i
      fin_cases i <;> simp [P,pderiv_X,Derivation.leibniz] at deriv <;>
        simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> linear_combination deriv
    exact Matrix.mulVec_injective_of_det_ne_zero det (zero.trans (Matrix.mulVec_zero M).symm)
  have irr := ternaryQuadric_irreducible_of_smooth P hom sm
  let I := Ideal.span {P}
  have pts := (curves I 2 T (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) big) (by decide)
  have sub : zeroBox (affineBinaryPolynomial q) T ⊆ {x : Vec K 2 | x ∈ integralBox K 2 T ∧
      Fin.snoc x 1 ∈ zeroLocus K I} := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have eq : eval (Fin.snoc x 1) P = affineBinaryValue q (x 0) (x 1) := by
      let z : Vec K 3 := Fin.snoc x 1
      change eval z P = _
      have h0 : z 0 = x 0 := Fin.snoc_castSucc (α := fun _ : Fin 3 ↦ K) 1 x (0:Fin 2)
      have h1 : z 1 = x 1 := Fin.snoc_castSucc (α := fun _ : Fin 3 ↦ K) 1 x (1:Fin 2)
      have h2 : z 2 = 1 := Fin.snoc_last (α := fun _ : Fin 3 ↦ K) 1 x
      simp [P,h0,h1,h2,affineBinaryValue]; ring
    intro p hp
    obtain ⟨r,eqp⟩ := Ideal.mem_span_singleton.mp hp
    change eval (Fin.snoc x 1) p = 0
    rw [eqp,map_mul,eq,(affineBinaryPolynomial_eval q x).symm.trans hx.2,zero_mul]
  apply (pts.subset sub).weaken
  have tp : 0 < T := by linarith
  simp only [Nat.cast_ofNat]
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ (c*2^2*Real.sqrt T)*(l*T^η) := mul_le_mul_of_nonneg_left (logs T big) (by positivity)
    _ = _ := by ring

theorem smoothBinaryConic_affineCount (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ (q : Vec K 6) (T : ℝ), 2 ≤ T → binaryCriticalLevel q ≠ 0 →
      CardBound (zeroBox (affineBinaryPolynomial q) T) (C*Real.sqrt T*T^η) :=
  smoothBinaryConic_affineCount_of_curves (curveCountingInput_of_published pub) K η hη

end DimensionGrowth
