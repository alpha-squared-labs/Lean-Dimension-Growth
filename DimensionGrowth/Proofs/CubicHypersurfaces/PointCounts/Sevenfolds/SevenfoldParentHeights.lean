/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.InitialSectionCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! Heights of the abnormal initial sections in nine coordinates. The
exceptional geometric locus contains every full frame of the rational
annihilator. The dyadic minimum widths and shear multiplicity are taken
over the original number field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem frameSection_normal {K : Type} [Field K] [NumberField K] {n r l : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (z : Fin r → Vec K n) (U : Submodule K (Vec K n))
    (rank : finrank K U = l) (span : Submodule.span K (Set.range z) = coordinateAnnihilator U)
    (T : Vec (Alg K) 3 →ₗ[Alg K] Vec (Alg K) n)
    (inside : LinearMap.range T ≤ (normalFrameMatrix (geometricFrame z)).mulVecLin.ker)
    (smooth : ∀ u ∈ singularCone (linearPullback T (geometric F)), u = 0) : normalInitialSection F U l := by
  apply normalInitial_of_smoothTernary hom rank T _ smooth
  have dual := congrArg coordinateAnnihilator span
  rw [coordinateAnnihilator_involutive] at dual
  rw [← dual,baseSpace_coordinateAnnihilator,baseSpace_span_frame,coordinateAnnihilator_frame]
  have eq : normalFrameMatrix (geometricFrame z) = (Matrix.of z).map (algebraMap K (Alg K)) := by
    ext i j
    simp only [normalFrameMatrix,geometricFrame,Matrix.of_apply,Equiv.symm_apply_apply,Matrix.map_apply]
  exact eq ▸ inside

/-- At either initial Plücker cutoff D, the number of abnormal parents is
O(D^(8+η)). The three geometric conditions compensate for the first-row
width in the independent-frame count. -/
theorem sevenfold_abnormalParentHeight (K : Type) [Field K] [NumberField K] (r l : ℕ)
    (cap : r+1 ≤ 3) (dims : r+1+l = 9) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9), F.IsHomogeneous 3 → geometric F ≠ 0 →
      dimAtMost (singularCone (geometric F)) 6 → ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K 9) | finrank K U = l ∧ planeHeight U ≤ D ∧
        ¬normalInitialSection F U l} (C*D^(8+η)) := by
  classical
  obtain ⟨b,cover⟩ := sevenfold_normalFrameCover (r+1) (Nat.succ_pos _) cap
  obtain ⟨a,ha,frames⟩ := grassmannFrame_count K b r 8
  obtain ⟨g,hg,bins⟩ := shortSubspace_minimumWidthCover K 9 (r+1) (Nat.succ_pos _) η hη
  refine ⟨g*(a*g^8),by positivity,?_⟩
  intro F hom nz sing D hD
  obtain ⟨Z,comp,dim,good⟩ := cover (Alg K) _ (hom.map _) nz sing
  obtain ⟨m,L,number,widths,fit⟩ := bins D hD
  let family := {U : Submodule K (Vec K 9) | finrank K U = l ∧ planeHeight U ≤ D ∧ ¬normalInitialSection F U l}
  let parts (j : Fin m) := {U ∈ family | ∀ i : Fin (r+1), 2*relMinimum (coordinateAnnihilator U) (i.val+1) ≤ L j i}
  have rank (U : Submodule K (Vec K 9)) (h : U ∈ family) : finrank K (coordinateAnnihilator U) = r+1 := by
    have sum := coordinateAnnihilator_rank U
    rw [show finrank K U = l from h.1] at sum
    omega
  have each (j : Fin m) : CardBound (parts j) (a*(g*D)^8) := by
    let S := coordinateAnnihilator '' parts j
    have count := frames S Z 3 (L j) (by omega) ((widths j).1 0) (widths j).2.1 comp dim (by
      rintro _ ⟨U,h,rfl⟩
      exact frame_of_minimumWidths _ (rank U h.1) _ h.2) (by
      rintro z _ ⟨U,h,eq⟩
      by_contra out
      obtain ⟨T,inside,smooth⟩ := good _ out
      exact h.1.2.2 (frameSection_normal hom z U h.1.1 eq.symm T inside smooth))
    have inj : Function.Injective (@coordinateAnnihilator K _ 9) := fun U V eq ↦
      (coordinateAnnihilator_involutive U).symm.trans ((congrArg coordinateAnnihilator eq).trans
        (coordinateAnnihilator_involutive V))
    have factor := pow_le_pow_right₀ ((widths j).1 0) cap
    have widthNonneg := Finset.prod_nonneg (s := Finset.univ) (fun i _ ↦ zero_le_one.trans ((widths j).1 i))
    refine ⟨Set.Finite.of_finite_image count.1 inj.injOn,?_⟩
    rw [← Set.ncard_image_of_injective _ inj]
    apply count.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ widthNonneg (widths j).2.2 8) (zero_le_one.trans ha)))
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le ((widths j).1 0)) _)).mpr
      (mul_le_mul_of_nonneg_left factor (mul_nonneg (zero_le_one.trans ha) (pow_nonneg widthNonneg _)))
  refine (cardBound_of_finite_cover family parts ?_ each).weaken ?_
  · intro U h
    obtain ⟨j,hj⟩ := fit (coordinateAnnihilator U) (rank U h) ((coordinateAnnihilator_height U).symm ▸ h.2.1)
    exact ⟨j,h,fun i ↦ (hj i).2⟩
  · rw [Fintype.card_fin]
    calc
      _ ≤ (g*D^η)*(a*(g*D)^8) := mul_le_mul_of_nonneg_right number (by positivity)
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hD) 8 η,Real.rpow_ofNat,mul_pow]; ring

end DimensionGrowth
