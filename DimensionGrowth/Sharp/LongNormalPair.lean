/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalTwoNormalFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalInitialSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount

import Mathlib.Tactic

/-! Retain the gain of the two smallest normal powers.
Adapted from AbnormalRankSixCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SharpSections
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

theorem longPairCount (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (F : Poly K 8), F.IsHomogeneous 3 → geometric F ≠ 0 →
      dimAtMost (singularCone (geometric F)) 5 → ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K 8) | finrank K U = 6 ∧ planeHeight U ≤ D ∧
        ¬normalInitialSection F U 6 ∧ D^(1/10:ℝ) ≤ relMinimum (coordinateAnnihilator U) 1} (C*D^(69/10:ℝ)) := by
  classical
  let η : ℝ := 1/10
  have hη : 0 < η := by norm_num [η]
  obtain ⟨b,cover⟩ := abnormalTwoNormal_frameCover
  obtain ⟨a,ha,frames⟩ := grassmannFrame_count K b 1 7
  obtain ⟨g,hg,bins⟩ := shortSubspace_minimumWidthCover K 8 2 (by decide) η hη
  refine ⟨g*(a*g^7),by positivity,?_⟩
  intro F hom nz sing D hD
  obtain ⟨Z,complex,dim,good⟩ := cover (Alg K) (geometric F) (hom.map _) nz sing
  obtain ⟨m,L,nb,widths,fit⟩ := bins D hD
  let family := {U : Submodule K (Vec K 8) | finrank K U = 6 ∧ planeHeight U ≤ D ∧ ¬normalInitialSection F U 6 ∧ D^(1/10:ℝ) ≤ relMinimum (coordinateAnnihilator U) 1}
  let parts (j : Fin m) := {U ∈ family | ∀ i : Fin 2, 2*relMinimum (coordinateAnnihilator U) (i.val+1) ≤ L j i}
  have rank (U : Submodule K (Vec K 8)) (h : U ∈ family) : finrank K (coordinateAnnihilator U) = 2 := by
    have sum := coordinateAnnihilator_rank U
    have dimU : finrank K U = 6 := h.1
    omega
  have each (j : Fin m) : CardBound (parts j) (a*(g*D)^7/D^(1/5:ℝ)) := by
    let S := coordinateAnnihilator '' parts j
    have count := frames S Z 4 (L j) (by decide) ((widths j).1 0) (widths j).2.1 complex dim (by
      rintro _ ⟨U,h,rfl⟩
      exact frame_of_minimumWidths _ (rank U h.1) _ h.2) (by
      rintro z _ ⟨U,h,eq⟩
      by_contra outside
      obtain ⟨T,inside,smooth⟩ := good _ outside
      exact h.1.2.2.1 (twoNormalFrame_normal hom z U h.1.1 eq.symm T inside smooth))
    have inj : Function.Injective (@coordinateAnnihilator K _ 8) := fun U V he ↦
      (coordinateAnnihilator_involutive U).symm.trans ((congrArg coordinateAnnihilator he).trans
        (coordinateAnnihilator_involutive V))
    have unit := (widths j).1 0
    have pos := zero_lt_one.trans_le unit
    by_cases nonempty : (parts j).Nonempty
    case neg =>
      rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
    obtain ⟨W,hW⟩ := nonempty
    have lower : D^(1/10:ℝ) ≤ L j 0 :=
      hW.1.2.2.2.trans ((le_mul_of_one_le_left ((Real.rpow_nonneg (zero_le_one.trans hD) _).trans hW.1.2.2.2) (by norm_num : (1:ℝ) ≤ 2)).trans (hW.2 0))
    have dp := zero_lt_one.trans_le hD
    have saving : D^(1/5:ℝ) ≤ (L j 0)^2 := by
      rw [show (1/5:ℝ) = 1/10*(2:ℕ) by norm_num,Real.rpow_mul_natCast dp.le]
      exact pow_le_pow_left₀ (by positivity) lower 2
    have nonneg : 0 ≤ ∏ i, L j i := Finset.prod_nonneg fun i _ ↦ zero_le_one.trans ((widths j).1 i)
    refine ⟨Set.Finite.of_finite_image count.1 inj.injOn,?_⟩
    rw [← Set.ncard_image_of_injective _ inj]
    apply count.2.trans
    calc
      _ = a*(∏ i, L j i)^7/(L j 0)^2 := by field_simp
      _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ nonneg (widths j).2.2 7) (zero_le_one.trans ha)) (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) saving)
  refine (cardBound_of_finite_cover family parts ?_ each).weaken ?_
  · intro U h
    obtain ⟨j,hj⟩ := fit (coordinateAnnihilator U) (rank U h) ((coordinateAnnihilator_height U).symm ▸ h.2.1)
    exact ⟨j,h,fun i ↦ (hj i).2⟩
  · rw [Fintype.card_fin]
    calc
      _ ≤ (g*D^η)*(a*(g*D)^7/D^(1/5:ℝ)) := mul_le_mul_of_nonneg_right nb (by positivity)
      _ = _ := by
        have dp := zero_lt_one.trans_le hD
        have eq : D^(69/10:ℝ) = D^η * D^7/D^(1/5:ℝ) := by
          rw [←Real.rpow_ofNat D 7, ←Real.rpow_add dp,←Real.rpow_sub dp]
          norm_num [η]
        rw [eq,mul_pow];ring

end DimensionGrowth.SharpSections
