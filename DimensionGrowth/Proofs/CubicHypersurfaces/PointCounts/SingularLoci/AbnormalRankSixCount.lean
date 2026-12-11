/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalTwoNormalFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalInitialSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount

/-! Rank-six parents in eight coordinates. All arithmetic frames of
their rank-two annihilators are counted. The four geometric conditions
save four powers of the smaller row width before division by shears. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem twoNormalFrame_normal {K : Type} [Field K] [NumberField K] {F : Poly K 8}
    (hom : F.IsHomogeneous 3) (z : Fin 2 → Vec K 8) (U : Submodule K (Vec K 8))
    (rank : finrank K U = 6) (span : Submodule.span K (Set.range z) = coordinateAnnihilator U)
    (T : Vec (Alg K) 3 →ₗ[Alg K] Vec (Alg K) 8)
    (inside : ∀ i, LinearMap.range T ≤ (normalPairRow (geometricFrame z) i).ker)
    (smooth : ∀ u ∈ singularCone (linearPullback T (geometric F)), u = 0) : normalInitialSection F U 6 := by
  apply normalInitial_of_smoothTernary hom rank T _ smooth
  have dual := congrArg coordinateAnnihilator span
  rw [coordinateAnnihilator_involutive] at dual
  rw [← dual,baseSpace_coordinateAnnihilator,baseSpace_span_frame,coordinateAnnihilator_frame]
  intro y hy
  change ((Matrix.of z).map (algebraMap K (Alg K))) *ᵥ y = 0
  funext i
  have h := inside i hy
  change (fun j ↦ geometricFrame z (finProdFinEquiv (i,j))) ⬝ᵥ y = 0 at h
  simpa only [geometricFrame,Equiv.symm_apply_apply,mulVec,Matrix.map_apply,Matrix.of_apply,Pi.zero_apply] using h

/-- The number of bad choices at Plücker height D is O(D^(7+η))
uniformly in the original eight-variable equation. -/
theorem abnormalRankSix_heightCount (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 8), F.IsHomogeneous 3 → geometric F ≠ 0 →
      dimAtMost (singularCone (geometric F)) 5 → ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K 8) | finrank K U = 6 ∧ planeHeight U ≤ D ∧
        ¬normalInitialSection F U 6} (C*D^(7+η)) := by
  classical
  obtain ⟨b,cover⟩ := abnormalTwoNormal_frameCover
  obtain ⟨a,ha,frames⟩ := grassmannFrame_count K b 1 7
  obtain ⟨g,hg,bins⟩ := shortSubspace_minimumWidthCover K 8 2 (by decide) η hη
  refine ⟨g*(a*g^7),by positivity,?_⟩
  intro F hom nz sing D hD
  obtain ⟨Z,complex,dim,good⟩ := cover (Alg K) (geometric F) (hom.map _) nz sing
  obtain ⟨m,L,nb,widths,fit⟩ := bins D hD
  let family := {U : Submodule K (Vec K 8) | finrank K U = 6 ∧ planeHeight U ≤ D ∧ ¬normalInitialSection F U 6}
  let parts (j : Fin m) := {U ∈ family | ∀ i : Fin 2, 2*relMinimum (coordinateAnnihilator U) (i.val+1) ≤ L j i}
  have rank (U : Submodule K (Vec K 8)) (h : U ∈ family) : finrank K (coordinateAnnihilator U) = 2 := by
    have sum := coordinateAnnihilator_rank U
    have dimU : finrank K U = 6 := h.1
    omega
  have each (j : Fin m) : CardBound (parts j) (a*(g*D)^7) := by
    let S := coordinateAnnihilator '' parts j
    have count := frames S Z 4 (L j) (by decide) ((widths j).1 0) (widths j).2.1 complex dim (by
      rintro _ ⟨U,h,rfl⟩
      exact frame_of_minimumWidths _ (rank U h.1) _ h.2) (by
      rintro z _ ⟨U,h,eq⟩
      by_contra outside
      obtain ⟨T,inside,smooth⟩ := good _ outside
      exact h.1.2.2 (twoNormalFrame_normal hom z U h.1.1 eq.symm T inside smooth))
    have inj : Function.Injective (@coordinateAnnihilator K _ 8) := fun U V he ↦
      (coordinateAnnihilator_involutive U).symm.trans ((congrArg coordinateAnnihilator he).trans
        (coordinateAnnihilator_involutive V))
    have unit := (widths j).1 0
    have pos := zero_lt_one.trans_le unit
    have factor : (L j 0)^2 ≤ (L j 0)^4 := pow_le_pow_right₀ unit (by decide)
    have remove : a*(∏ i, L j i)^7*(L j 0)^2/(L j 0)^4 ≤ a*(∏ i, L j i)^7 :=
      (div_le_iff₀ (pow_pos pos _)).mpr (mul_le_mul_of_nonneg_left factor
        (mul_nonneg (zero_le_one.trans ha) (pow_nonneg (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans ((widths j).1 i)) _)))
    refine ⟨Set.Finite.of_finite_image count.1 inj.injOn,?_⟩
    rw [← Set.ncard_image_of_injective _ inj]
    exact count.2.trans (remove.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans ((widths j).1 i)) (widths j).2.2 _) (zero_le_one.trans ha)))
  refine (cardBound_of_finite_cover family parts ?_ each).weaken ?_
  · intro U h
    obtain ⟨j,hj⟩ := fit (coordinateAnnihilator U) (rank U h) ((coordinateAnnihilator_height U).symm ▸ h.2.1)
    exact ⟨j,h,fun i ↦ (hj i).2⟩
  · rw [Fintype.card_fin]
    calc
      _ ≤ (g*D^η)*(a*(g*D)^7) := mul_le_mul_of_nonneg_right nb (by positivity)
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hD) 7 η,Real.rpow_ofNat,mul_pow]; ring

end DimensionGrowth
