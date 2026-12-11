/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourThreeRowMiddle
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPolarCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives

/-! The radical of a transverse binary form in the three-row range is
an original singular five-space, of height at most a constant times
B^(33/25). This is below the B^(3/2) regular polar bound. -/
public noncomputable section
open Module
namespace DimensionGrowth

theorem threeRow_rankTwo_radical (K : Type) [Field K] [NumberField K] (D : ℝ) :
    ∃ T≥(1:ℝ),∀ (F : Poly K 10) (B : ℝ) (W : Submodule K (Vec K 10)) (A H : Submodule (Alg K) (Vec (Alg K) 10)),
      geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤B^(19/25:ℝ) → finrank K W+3=10 →
      planeHeight W≤D*(coeffHeight F)^(14/19:ℝ) → normalFlag (geometric F) A (baseSpace W) H 2 →
      ∃ U : Submodule K (Vec K 10),baseSpace U=A ∧ finrank K U=5 ∧ kernelSpace F≤U ∧ (U:Set _)⊆singularCone F ∧
        planeHeight U≤T*B^(33/25:ℝ) := by
  obtain ⟨c,cp,bound⟩ := geometricTransverse_overClosure K 10
  let T := max 1 (c*D)
  refine ⟨T,le_max_left ..,?_⟩
  intro F B W A H geo cod two low dim small flag
  let U := planeFieldPoints K A
  have span : planeFieldPoints K (baseSpace W)=W := planeFieldPoints_extension (L:=Alg K) W
  have desc : baseSpace U=A := normalFlag_radical_descends geo.1 flag (by rw [span])
  have rd : finrank K U+2=finrank K W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,r⟩ := flag
    rwa [←desc,baseSpace_finrank,baseSpace_finrank] at r
  have ⟨inside,sing⟩ := normalFlag_descendedRadical geo.1 cod U (desc.symm ▸ flag) (by rwa [baseSpace_finrank])
  have hp : 0<coeffHeight F := Height.mulHeight_pos _
  have raw := bound F A (baseSpace W) H 2 geo.1 geo.irreducible.ne_zero flag
  rw [←desc,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at raw
  norm_num at raw
  refine ⟨U,desc,by omega,inside,sing,?_⟩
  calc planeHeight U ≤ planeHeight U*geometricPlaneHeight K H := le_mul_of_one_le_right
          (Height.mulHeight_pos _).le (geometricPlaneHeight_one_le H)
       _ ≤ c*coeffHeight F*planeHeight W := raw
       _ ≤ c*coeffHeight F*(D*(coeffHeight F)^(14/19:ℝ)) := mul_le_mul_of_nonneg_left small (mul_nonneg cp.le hp.le)
       _ = c*D*(coeffHeight F)^(1+14/19:ℝ) := by rw [Real.rpow_add hp,Real.rpow_one];ring
       _ ≤ T*(B^(19/25:ℝ))^(1+14/19:ℝ) := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow hp.le low (by norm_num))
          (Real.rpow_nonneg hp.le _) (zero_le_one.trans (le_max_left ..))
       _ = T*B^(33/25:ℝ) := by rw [←Real.rpow_mul (by linarith : 0≤B)];norm_num

end DimensionGrowth
