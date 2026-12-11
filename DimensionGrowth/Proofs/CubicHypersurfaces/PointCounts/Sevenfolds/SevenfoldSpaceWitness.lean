/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPolarCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionCoverMoment
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! A short integral vector supplies a projective witness at the height of
its own three-space. The same vector tests the short-vertex cutoff. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A rational three-space has a nonzero *original integral vector* of
relative width at most a uniform multiple of the fourth root of its height. -/
theorem threeSpace_shortVector (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ L ≥ (1:ℝ), ∀ W : Submodule K (Vec K n), finrank K W = 4 →
      ∃ v ∈ W, v ≠ 0 ∧ v ∈ integralBox K n (L*(planeHeight W)^(1/4:ℝ)) := by
  obtain ⟨a,ha,first⟩ := firstMinimum_pow_le_planeHeight K n lattice
  let L := 2*a^(1/4:ℝ)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow ha (by norm_num))
  refine ⟨L,hL,?_⟩
  intro W rank
  let i : Fin (finrank K W) := ⟨0,by omega⟩
  have unit := relMinimum_one_le W (le_refl 1) (by omega)
  obtain ⟨basis,box⟩ := relativeMinimumBasis W
  have pow := first W (by omega)
  rw [rank] at pow
  have hJ : 0 ≤ planeHeight W := (Height.mulHeight_pos _).le
  have root : relMinimum W 1 ≤ (a*planeHeight W)^(1/4:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (zero_le_one.trans unit) (mul_nonneg (zero_le_one.trans ha) hJ) (by norm_num),
      Real.rpow_ofNat]
    exact pow
  rw [Real.mul_rpow (zero_le_one.trans ha) hJ] at root
  have width : 2*relMinimum W 1 ≤ L*(planeHeight W)^(1/4:ℝ) := by
    rw [show L = _ from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left root (by norm_num)
  exact ⟨basis i,(basis i).property,fun h ↦ basis.ne_zero i (Subtype.ext h),
    (box i).1,fun j v ↦ ((box i).2 j v).trans width⟩

/-- After removing short singular polars, each remaining short contained
space through q admits a smooth rational witness. Its height is tied to that
space's Plücker height and hence remains available in each dyadic shell. -/
def sevenfoldSmoothResidual {K : Type} [Field K] [NumberField K] (F : Poly K 9) (B R L : ℝ) :=
  {q ∈ atHeight (hypersurface F) B | ¬shortIntegralSection F q.rep R ∧ ¬onCubicSixSpace F q ∧
    ∀ W : Submodule K (Vec K 9), q.rep ∈ W → planeHeight W ≤ R → finrank K W = 4 →
      (∀ y ∈ W, eval y F = 0) → ∃ p : Point K 9, p.rep ∈ W ∧ p.rep ∉ singularCone F ∧
        p.mulHeight ≤ L*(planeHeight W)^(1/4:ℝ)}

theorem sevenfoldGaussImage_of_fixedDegrees_and_witnesses (bases : Claim.fivefoldBase)
    (quotient : Claim.shortVertexQuotient) (six : Claim.cubicSixfolds)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (flags : Claim.shortFlags) (higher : FixedHigherDegreeHypersurfaceBounds)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (remainder : ∀ (K : Type) [Field K] [NumberField K] (ε : ℝ), 0 < ε → ∀ L ≥ (1:ℝ),
      ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
        2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
        (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
        CardBound (sevenfoldSmoothResidual F B (A*B^(5/8:ℝ)) L) (C*B^(7+ε))) :
    Claim.sevenfoldGaussImage := by
  apply sevenfoldGaussImage_of_outsideSections bases quotient six nonnormal flags
  intro K _ _ ε hε
  obtain ⟨L,hL,vector⟩ := threeSpace_shortVector lattice K 9
  obtain ⟨M,A,C,hM,hA,hC,count⟩ := remainder K ε hε L hL
  let D := L*A^(1/4:ℝ)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hA (by norm_num))
  obtain ⟨a,ha,singular⟩ := sevenfoldSingularPolars_of_fixedDegrees six higher desc proj quad boxes K hD
  refine ⟨max M D,A,a+C,lt_max_of_lt_left hM,hA,add_pos ha hC,?_⟩
  intro F B geo hB normal rank free scope
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  let R := A*B^(5/8:ℝ)
  let T := D*B^(5/32:ℝ)
  have width : T ≤ max M D*B := mul_le_mul (le_max_right ..)
    ((Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (5/32:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    (Real.rpow_nonneg pos.le _) (zero_le_one.trans (hD.trans (le_max_right ..)))
  have freeM : shortFree F (M*B) := fun v hv ↦ free v ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le)⟩
  have rest := count F B geo hB normal rank freeM scope
  have paid := (singular F B geo normal rank hB).weaken (show a*B^7 ≤ a*B^(7+ε) by
    rw [← Real.rpow_ofNat B 7]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) ha.le)
  rw [add_mul]
  apply (paid.union rest).subset
  rintro q ⟨hq,out⟩
  by_cases hit : onCubicSixSpace F q ∨ shortSingularPolar F q T
  · exact Or.inl ⟨hq,hit⟩
  refine Or.inr ⟨hq,out,fun h ↦ hit (Or.inl h),?_⟩
  intro W inside cap rk van
  obtain ⟨v,hv,nv,box⟩ := vector W rk
  let p := Projectivization.mk K v nv
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep K v nv
  change (s:K) • v = p.rep at rep
  have inW : p.rep ∈ W := rep ▸ W.smul_mem _ hv
  have hJ : 1 ≤ planeHeight W := Height.one_le_mulHeight _
  have height : p.mulHeight ≤ L*(planeHeight W)^(1/4:ℝ) := by
    rw [Projectivization.mulHeight_mk]
    exact height_of_integralWidth v (one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hJ (by norm_num)))
      (fun i ↦ ⟨box.1 i,box.2 i⟩)
  have cap' : L*(planeHeight W)^(1/4:ℝ) ≤ T := calc
    _ ≤ L*R^(1/4:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hJ) cap (by norm_num))
      (zero_le_one.trans hL)
    _ = _ := by dsimp only [R,T,D]; rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pos.le _),
        ← Real.rpow_mul pos.le,show (5/8:ℝ)*(1/4) = 5/32 by norm_num]; ring
  have nonvertex : polar F p.rep ≠ 0 := by
    intro flat
    let V := LinearMap.ker (Fintype.linearCombination K fun j ↦ pderiv j F)
    have h : p.rep ∈ V := flat
    have vin : v ∈ V := (Submodule.smul_mem_iff V s.ne_zero).mp (rep.symm ▸ h)
    exact nv (free v ⟨vin,box.1,fun i w ↦ (box.2 i w).trans (cap'.trans width)⟩)
  exact ⟨p,inW,fun sp ↦ hit (Or.inr ⟨p,sp,height.trans cap',nonvertex,polar_vanishes_on_subspace van inW _ inside⟩),height⟩

theorem sevenfoldGaussImage_of_smoothWitnesses (bases : Claim.fivefoldBase)
    (quotient : Claim.shortVertexQuotient) (six : Claim.cubicSixfolds)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (flags : Claim.shortFlags) (pub : Claim.publishedCounting)
    (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection) (quad : Claim.quadrics)
    (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (remainder : ∀ (K : Type) [Field K] [NumberField K] (ε : ℝ), 0 < ε → ∀ L ≥ (1:ℝ),
      ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
        2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
        (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
        CardBound (sevenfoldSmoothResidual F B (A*B^(5/8:ℝ)) L) (C*B^(7+ε))) :
    Claim.sevenfoldGaussImage :=
  sevenfoldGaussImage_of_fixedDegrees_and_witnesses bases quotient six nonnormal flags (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc proj quad boxes lattice remainder

end DimensionGrowth
