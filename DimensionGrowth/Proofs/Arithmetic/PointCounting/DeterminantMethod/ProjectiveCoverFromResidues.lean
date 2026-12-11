/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverFiniteLower
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverDeterminantBudget
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! Global projective determinant cover over each fixed number field from
the finite-field hypersurface count, by comparison on balanced equations. -/

public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth

/-- The affine point count in the dimension and degree of the cone suffices
for the full covering estimate at this one dimension and degree. -/
theorem projectiveCoverAt_of_goodConeCount (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 1 ≤ e) (degree : 2 ≤ δ) (ff : finiteFieldGoodConeCountAt (e+1) δ) :
    projectiveCoverAt K e δ := by
  apply projectiveCoverAt_of_boundedSmooth K e δ (by omega)
  intro E exponent
  obtain ⟨D,hD,balance⟩ := projectiveCover_integralModel K
  obtain ⟨A,hA,alternative⟩ := projectiveCover_or_hilbertMinor K
  obtain ⟨C,cp,lower⟩ := projectiveBalanced_finiteLowerOfGoodCone K e δ (by omega) degree ff A D hA hD
  obtain ⟨L,lp,upper⟩ := projectiveCover_minorUpper K (e+1) δ A hA
  obtain ⟨H,select⟩ := projectiveCover_determinantBudget e δ (by omega) degree exponent cp lp
  refine ⟨H,?_⟩
  intro F T form hT coeff
  obtain ⟨Q,a,model,hom,irreducible,height,width,_⟩ := balance F form
  let f := MvPolynomial.map (algebraMap (𝓞 K) K) Q
  have nz : Q ≠ 0 := by
    rintro rfl
    exact irreducible.ne_zero (by simp [geometric])
  obtain ⟨t,ht,cost,strict⟩ := select T (coeffHeight F) hT (Height.one_le_mulHeight _) coeff
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have covering' : smoothProjectiveCovering f T (t+1:ℕ) := by
    rcases alternative f T ⟨hom.map _,irreducible⟩ degree ht with covered | ⟨rows,nonzero⟩
    · exact covered
    have above := upper Q T hom nz (by omega) ht (by linarith) rows nonzero
    have below := lower Q hom irreducible (height.symm ▸ width) T _ t rows t one nonzero
    dsimp only at above below strict
    rw [height] at above below
    exact (strict.not_ge (below.trans above)).elim
  obtain ⟨m,G,deg,ghom,proper,points⟩ := covering'
  refine ⟨m,G,deg.trans cost,ghom,?_,?_⟩
  · intro dvd
    apply proper
    rw [show f=(a:K) • F from model,smul_eq_C_mul]
    exact (associated_unit_mul_left _ _ (a.isUnit.map MvPolynomial.C)).dvd_iff_dvd_left.mpr dvd
  · intro p hp
    apply points
    simpa only [f,model,smul_eq_C_mul,hypersurface,singularCone,pderiv_C_mul,map_mul,eval_C,a.ne_zero,
      mul_eq_zero,false_or] using hp

theorem projectiveCoverAt_of_coneCount (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 1 ≤ e) (degree : 2 ≤ δ) (ff : finiteFieldConeCountAt (e+1) δ) :
    projectiveCoverAt K e δ :=
  projectiveCoverAt_of_goodConeCount K e δ dim degree (finiteFieldGoodConeCount_of_all ff)

theorem projectiveCoverAt_of_finiteFieldCount (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 1 ≤ e) (degree : 2 ≤ δ) (ff : finiteFieldHypersurfaceCountAt (e+1) δ) :
    projectiveCoverAt K e δ :=
  projectiveCoverAt_of_coneCount K e δ dim degree (finiteFieldConeCount_of_affine ff)

/-- The finite-field point estimate implies the complete projective cover
with the Paredes--Sasyk degree bound, including singular points, arbitrary
coefficient height and nonprincipal coordinate ideals. -/
theorem projectiveCover_of_finiteFieldCount (ff : Claim.finiteFieldHypersurfaceCount) :
    Claim.globalProjectiveCover := fun K _ _ e δ dim degree ↦
  projectiveCoverAt_of_finiteFieldCount K e δ dim degree (ff (e+1) δ (by omega) degree)

/-- Every geometrically integral quadric over a fixed number field admits
the exact height-sensitive cover. The finite-field quadric count is proved. -/
theorem projectiveQuadricCover (K : Type) [Field K] [NumberField K] (e : ℕ) (dim : 1 ≤ e) :
    projectiveCoverAt K e 2 :=
  projectiveCoverAt_of_finiteFieldCount K e 2 dim (by decide) (finiteFieldQuadric_source (e+1) (by omega))

end DimensionGrowth
