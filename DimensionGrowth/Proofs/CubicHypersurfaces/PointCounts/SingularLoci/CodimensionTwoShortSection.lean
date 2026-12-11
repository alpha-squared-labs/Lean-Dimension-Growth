/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoHeightBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoRadicalCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoBinaryDeterminant
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The invariant subspace in `Claim.codimensionTwo` at the height required by
`Claim.invariantVertexSmallHeight`. Every plane height in the conclusion uses the given ground
field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem codimTwoFlag_shortSectionHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ D≥(1:ℝ), ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      geoForm 3 F → 8≤effective F → 1≤B → shortFree F B → coeffHeight F≤B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+2=n → 3≤R →
      ∃ E : Submodule K (Vec K n), invariantSection F H E ∧ 7≤finrank K E ∧
        planeHeight E≤D*B^((finrank K E:ℝ)/3) := by
  obtain ⟨p,_,transverse⟩ := geometricTransverse_overClosure K n
  obtain ⟨q,hq,factors⟩ := codimTwoFlag_factorHeights K n
  obtain ⟨b,_,binary⟩ := binaryRadical_determinantHeight K n
  obtain ⟨l,_,vertex⟩ := shortFree_vertexHeight K n
  let c := max (max p q) (max b l)
  have pc : p≤c := (le_max_left p q).trans (le_max_left ..)
  have qc : q≤c := (le_max_right p q).trans (le_max_left ..)
  have bc : b≤c := (le_max_left b l).trans (le_max_right ..)
  have lc : l≤c := (le_max_right b l).trans (le_max_right ..)
  have hc := hq.trans qc
  refine ⟨c^4,one_le_pow₀ hc,?_⟩
  intro F B H A S R geo essential hb free low flag width rk
  let U := planeFieldPoints K A
  let Z := planeFieldPoints K S
  obtain ⟨ds,da⟩ := codimTwoFlag_groundSpaces geo flag width
  have dz : finrank K Z=finrank (Alg K) S := by rw [←ds,baseSpace_finrank]
  have ht := transverse F A S (baseSpace H) R geo.1 geo.irreducible.ne_zero flag
  rw [←da,←ds,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at ht
  have positive (T : Submodule K (Vec K n)) : 0<planeHeight T := Height.mulHeight_pos _
  have cf : 0≤coeffHeight F := (Height.mulHeight_pos _).le
  have det : planeHeight U*planeHeight H^((R:ℝ)/2)≤c*coeffHeight F^((R:ℝ)/2)*planeHeight Z :=
    ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pc (Real.rpow_nonneg cf _)) (positive Z).le)
  have rankThree (eq : R=3) : ∃ v>0, planeHeight Z^3*v≤c*coeffHeight F^3*planeHeight U ∧ B^2≤c*v := by
    subst R
    obtain ⟨eight,dim,L,W,sur,ker,rangeW,kerW,tensor⟩ := codimTwo_rankThreeCoordinates geo essential flag width
    have bh := binary F U Z (kernelSpace F) L W geo.1 dim sur ker rangeW kerW tensor
    have lower := vertex F 1 B le_rfl (zero_le_one.trans hb) (by simpa only [one_mul] using free)
    have exp : 2≤n-effective F := by omega
    refine ⟨planeHeight (kernelSpace F),positive _,bh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bc (pow_nonneg cf _)) (positive U).le),?_⟩
    exact (pow_le_pow_right₀ hb exp).trans (lower.trans (mul_le_mul_of_nonneg_right lc (positive _).le))
  obtain ⟨E,inv,large,alt⟩ : ∃ E : Submodule K (Vec K n), invariantSection F H E ∧ 7≤finrank K E ∧
      ((planeHeight E=planeHeight Z ∧ planeHeight Z^3≤c*coeffHeight F*planeHeight H^3) ∨
        planeHeight E*planeHeight Z≤c*coeffHeight F*planeHeight H^2) := by
    rcases factors F H A S R geo flag width with ⟨inv,cube⟩ | ⟨E,inv,dim,mix⟩
    · exact ⟨Z,inv,by omega,Or.inl ⟨rfl,cube.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right qc cf) (pow_nonneg (positive H).le _))⟩⟩
    · exact ⟨E,inv,by dsimp [Z] at dz; omega,Or.inr (mix.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right qc cf) (sq_nonneg _)))⟩
  have budget := codimTwo_heightBudget (show 1≤planeHeight U from Height.one_le_mulHeight _) (positive H)
    (show 1≤planeHeight Z from Height.one_le_mulHeight _) (positive E) (Height.one_le_mulHeight _) hc hb rk low det alt rankThree
  have dim : (7:ℝ)≤finrank K E := by exact_mod_cast large
  exact ⟨E,inv,large,budget.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
    (by linarith)) (pow_nonneg (zero_le_one.trans hc) _))⟩

end DimensionGrowth
