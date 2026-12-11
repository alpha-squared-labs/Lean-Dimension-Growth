/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoFlagBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoTangentFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The rank-two arithmetic alternative in the polar pencil estimates in singular codimension
four. Smooth points are grouped by their actual tangent hyperplanes over the number field. The
enlargement of the displacement box and the polynomial coefficient budget are independent of the
radius used to exclude vertex vectors. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- The rank-two alternative with a fixed multiple of the displacement
width, as required after dividing by a possibly nonprincipal ideal.
The coefficient height need only be polynomial in the point height. -/
theorem originalRankTwo_scaled (lattice : Claim.latticeMinima) (pair : Claim.twoShortDirections)
    (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A M η : ℝ) (ao : 1≤A) (mo : 1≤M) (loss : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → singularCodim F 4 →
      2≤B → shortFree F B → coeffHeight F≤A*B^A → let L := B^(1/5:ℝ)
      CardBound {h ∈ integralBox K n (M*L) | eval h F=0 ∧ (hessian F h).rank≤2} (C*L^(n-5)) ∨
        CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨d,planes⟩ := rankTwo_rationalTangentFlags n (by omega)
  obtain ⟨V,vp,flag⟩ := rankTwoFlag_boxAlternative lattice pair K n A M η ao mo loss
  obtain ⟨S,sp,singular⟩ := codimFour_singularBox boxes K n
  let C := max V (S*M^(n-5)+d*V)
  refine ⟨C,vp.trans_le (le_max_left ..),?_⟩
  intro F B geo cod two short coeff L
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  have normal : ¬singularCodim F 1 := by
    rintro ⟨i,di,ni⟩
    obtain ⟨j,dj,nj⟩ := cod
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  by_cases counted : CardBound (zeroBox F B) (V*B^((n:ℝ)-2+η))
  · exact Or.inr (counted.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)))
  left
  obtain ⟨T,size,dim,cover⟩ := planes K F geo
  let piece (H : T) := ((sectionVertexSpace F H.val : Submodule K _) : Set _) ∩ integralBox K n (M*L)
  let smooth := {x∈integralBox K n (M*L) | eval x F=0 ∧ gradientAt F x≠0 ∧ (hessian F x).rank≤2}
  have each (H : T) : CardBound (piece H) (V*L^2) :=
    (flag F B H.val (sectionVertexSpace F H.val) geo normal two coeff
      (sectionVertex_invariant F H.val (dim _ H.property)) short).resolve_right counted
  have occupied := cardBound_of_finite_cover smooth piece (by
    rintro x ⟨box,onF,regular,rank⟩
    obtain ⟨H,ht,member⟩ := cover x onF regular rank
    exact ⟨⟨H,ht⟩,member,box⟩) each
  have smoothBound : CardBound smooth ((d*V)*L^(n-5)) := by
    apply occupied.weaken
    rw [Fintype.card_coe,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) vp.le)
      (pow_le_pow_right₀ lo (by omega : 2≤n-5)) (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) vp.le)
  have sing := singular F (M*L) geo.1 cod (one_le_mul_of_one_le_of_one_le mo lo)
  rw [mul_pow,←mul_assoc] at sing
  have all := sing.union smoothBound
  rw [←add_mul] at all
  apply (all.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans lo) _))).subset
  rintro h ⟨box,onF,rank⟩
  by_cases reg : gradientAt F h≠0
  · exact Or.inr ⟨box,onF,reg,rank⟩
  exact Or.inl ⟨box,onF,fun i ↦ congrFun (not_ne_iff.mp reg) i⟩

/-- The rank-two displacement alternative `Claim.originalRankTwo` follows from the bound at unit
displacement width and coefficient cutoff `B^(19/25)`. -/
theorem originalRankTwo_of_tangentFlags (lattice : Claim.latticeMinima) (pair : Claim.twoShortDirections)
    (boxes : Claim.boxesAndGrid) : Claim.originalRankTwo := by
  intro K _ _ n b η hn _ loss
  obtain ⟨C,_,bound⟩ := originalRankTwo_scaled lattice pair boxes K n hn 1 1 η le_rfl le_rfl loss
  refine ⟨C,?_⟩
  intro F B geo cod _ two free coeff
  have bo : 1≤B := by linarith
  have wide : coeffHeight F≤1*B^(1:ℝ) := by
    rw [one_mul]
    exact coeff.trans (Real.rpow_le_rpow_of_exponent_le bo (by norm_num))
  simpa only [one_mul] using bound F B geo cod two free wide

end DimensionGrowth
