/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTheorem
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives

/-! A codimension-three span of height O(H(F)) pays for a transverse flag
of rank three. Its radical descends and has height O(H(F)^(5/2)). -/
public noncomputable section
open Module
namespace DimensionGrowth

@[expose] def smallRankThreeFlag {K : Type} [Field K] [NumberField K] {n : ℕ} (D : ℝ) (F : Poly K n) : Prop :=
  ∃ (W : Submodule K (Vec K n)) (A H : Submodule (Alg K) (Vec (Alg K) n)),
    finrank K W+3=n ∧ planeHeight W≤D*coeffHeight F ∧ normalFlag (geometric F) A (baseSpace W) H 3

/-- The normal hyperplane may be geometric. The small span and the
radical used for the count both descend to the original field. -/
theorem smallRankThreeFlag_count (K : Type) [Field K] [NumberField K] (D : ℝ) (_du : 1≤D) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ smallRankThreeFlag D F) := by
  obtain ⟨c,cp,bound⟩ := geometricTransverse_overClosure K 10
  let T := max 1 (c*D)
  obtain ⟨M,mu,count⟩ := fiveSpaceSmallRadical_pairFlag latticeMinima divisibilityOnFlag K 10 (by decide) T (le_max_left ..)
  refine ⟨M,mu,fun ε ep ↦ ?_⟩
  obtain ⟨N,np,points⟩ := count ε ep
  refine ⟨N,np,?_⟩
  rintro F geo B two ⟨rank,cod,low,free,W,A,H,dim,small,flag⟩
  let U := planeFieldPoints K A
  have span : planeFieldPoints K (baseSpace W)=W := planeFieldPoints_extension (L:=Alg K) W
  have desc : baseSpace U=A := normalFlag_radical_descends geo.1 flag (by rw [span])
  have rd : finrank K U+3=finrank K W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,r⟩ := flag
    rwa [←desc,baseSpace_finrank,baseSpace_finrank] at r
  apply points F geo B two
  refine ⟨rank,cod,low,free,U,baseSpace W,H,3,desc.symm ▸ flag,by rw [baseSpace_finrank];omega,by decide,by omega,?_⟩
  have raw := bound F A (baseSpace W) H 3 geo.1 geo.irreducible.ne_zero flag
  rw [←desc,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at raw
  have hh := Real.one_le_rpow (geometricPlaneHeight_one_le H) (by norm_num : 0≤((3:ℕ):ℝ)/2)
  have fp : 0<coeffHeight F := Height.mulHeight_pos _
  have bo : 1≤B := by linarith
  calc planeHeight U ≤ planeHeight U*(geometricPlaneHeight K H)^(((3:ℕ):ℝ)/2) :=
          le_mul_of_one_le_right (Height.mulHeight_pos _).le hh
       _ ≤ c*(coeffHeight F)^(((3:ℕ):ℝ)/2)*planeHeight W := raw
       _ ≤ c*(coeffHeight F)^(((3:ℕ):ℝ)/2)*(D*coeffHeight F) :=
         mul_le_mul_of_nonneg_left small (mul_nonneg cp.le (Real.rpow_nonneg fp.le _))
       _ = (c*D)*(coeffHeight F)^(5/2:ℝ) := by
         rw [show (5/2:ℝ)=((3:ℕ):ℝ)/2+1 by norm_num,Real.rpow_add fp,Real.rpow_one];ring
       _ ≤ T*(B^(19/25:ℝ))^(5/2:ℝ) := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow fp.le low (by norm_num))
          (Real.rpow_nonneg fp.le _) (zero_le_one.trans (le_max_left ..))
       _ ≤ T*B^2 := by
         rw [←Real.rpow_mul (zero_le_one.trans bo)]
         apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left ..))
         exact (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)*(5/2)≤2)).trans_eq (Real.rpow_ofNat ..)

end DimensionGrowth
