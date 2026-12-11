/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSmallRadicalCount
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Projective transfer of the small conjugate-radical case. The
hypothesis bounds a single geometric height relative to the ground field.
The linear resultant and `Claim.conjugateRadicalPair` then count original points. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The finite-model hypothesis in `Claim.conjugateRadicalPair` is the original relative height
of the same geometric radical, independent of its field of definition. -/
theorem geometricFlagHeightLE_iff {K : Type} [Field K] [NumberField K] {n : ℕ}
    (A : Submodule (Alg K) (Vec (Alg K) n)) (bound : ℝ) :
    geometricFlagHeightLE A bound ↔ geometricPlaneHeight K A ≤ bound := by
  constructor
  · rintro ⟨L,fd,nf,U,model,small⟩
    change planeFieldExtension (Alg K) U = A at model
    have points : planeFieldPoints L A = U := model ▸ planeFieldPoints_extension (L:=Alg K) U
    have defines : planeFieldExtension (Alg K) (planeFieldPoints L A) = A := points ▸ model
    rw [geometricPlaneHeight_eq A L defines]
    change planeHeight (planeFieldPoints L A) ^ ((finrank K L : ℝ)⁻¹) ≤ bound
    rwa [points]
  · intro small
    obtain ⟨L,fd,_,_,model⟩ := commonField_geometricPlanes K (fun _ : Unit ↦ A) (fun _ : Empty ↦ 0)
    let _ : FiniteDimensional K L := fd
    let _ : NumberField L := NumberField.of_module_finite K L
    refine ⟨L,fd,inferInstance,planeFieldPoints L A,model (),?_⟩
    change planeHeightInField L A ≤ bound
    rwa [← geometricPlaneHeight_eq A L (model ())]

theorem conjugateRadicals_projective (boxes : Claim.boxesAndGrid) (pairBound : Claim.conjugateRadicalPair)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ P : ConjugateRadicalFlags F, geometricPlaneHeight K P.first ≤ A₀*B^2) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a₁,ha₁,heights⟩ := conjugateRadicals_individualHeight K n hn A₀ one
  let a := max a₁ A₀
  have ha : 1 ≤ a := ha₁.trans (le_max_left ..)
  let coord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,hm,transfer⟩ := projectiveBoxInCoordinates coord
  have M : 1 ≤ a*m := one_le_mul_of_one_le_of_one_le ha hm
  refine ⟨a*m,M,?_⟩
  intro η pos
  obtain ⟨c,box⟩ := pairBound K n a η hn ha pos
  obtain ⟨d,hd,line⟩ := eightVariable_singularLineCount quotientMonomials boxes latticeMinima
    resultantCount K n hn 1 le_rfl η pos
  let e := (n:ℝ)-2+η
  let C := max d (c*m^e)
  refine ⟨C,hd.trans_le (le_max_left ..),?_⟩
  rintro F geo B big ⟨eff,cod,coeff,free,P,individual⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have mp := zero_lt_one.trans_le hm
  have scale : B ≤ m*B := le_mul_of_one_le_left bp.le hm
  have original : shortFree F B := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (le_mul_of_one_le_left bp.le M)⟩
  have cap : coeffHeight F ≤ a*(m*B)^(19/25:ℝ) :=
    (coeff.trans (Real.rpow_le_rpow bp.le scale (by norm_num))).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (mul_nonneg mp.le bp.le) _) ha)
  have smallIndividual := (geometricFlagHeightLE_iff P.first (a*(m*B)^2)).mpr
    (individual.trans (mul_le_mul (le_max_right ..) (pow_le_pow_left₀ bp.le scale 2) (sq_nonneg _) (zero_le_one.trans ha)))
  obtain ⟨I,D,inter,sum,smallSum⟩ := box F (m*B) geo eff cod (big.trans scale)
    (by rwa [← mul_assoc]) cap P.hyperplane P.first P.second P.firstSpan P.secondSpan P.rank P.ranks
    P.firstFlag P.secondFlag P.width P.distinctRadicals P.distinctSpans P.firstInIntersection P.secondInIntersection
    P.orbit P.sectionPair P.swaps smallIndividual
  rcases heights F B P I D geo eff cod bo original inter sum individual with ⟨incl,sing,dim,small⟩ | small
  · exact (line F geo B big ⟨eff,coeff,original,I,incl,sing,dim,by simpa only [one_mul] using small⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _))
  have estimate := smallSum (small.trans (mul_le_mul (le_max_left ..) (pow_le_pow_left₀ bp.le scale 2) (sq_nonneg _) (zero_le_one.trans ha)))
  have projective := transfer F geo.1 B bo
  rw [show linearPullback coord.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at projective
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr projective).trans (estimate.2.trans ?_)⟩
  change c*(m*B)^e ≤ C*B^e
  rw [Real.mul_rpow mp.le bp.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _)

end DimensionGrowth
