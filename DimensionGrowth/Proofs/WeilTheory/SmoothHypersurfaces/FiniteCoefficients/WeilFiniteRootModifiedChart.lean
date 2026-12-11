/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootChartImage

/-! The finite-root chart in the resolved ambient and the defining
ideal of the compactification on this chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem openKerRestriction {Z O Y : Scheme} (i : Z ⟶ O) (s : O ⟶ Y)
    [IsOpenImmersion s] [QuasiCompact (i ≫ s)] : (i ≫ s).ker.comap s = i.ker := by
  ext U : 2
  have sq : IsPullback i (𝟙 Z) s (i ≫ s) := IsPullback.of_vert_isIso_mono ⟨by simp⟩
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (i ≫ s) i (𝟙 Z) s sq U).symm

variable (R : Type) [CommRing R] (m : ℕ) (a : Fin (m+1))
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "U₀" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "A₀" => Poly R (m+2)
local notation "c₀" => finiteRootSpatialChart R m a

theorem finiteRootSpatialChart_in_rootOpen : Set.range (c₀) ⊆ Set.range (U₀).ι := by
  rw [Scheme.Opens.range_ι,← projectiveSpaceOver.range_affineChart 1 0 (finSuccAboveEquiv 0) (P₀)]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

variable (r s : ℕ)
local notation "p₀" => (phaseModifiedAmbient R (m+1) r s).hom
local notation "M₀" => (phaseModifiedAmbient R (m+1) r s).left
local notation "c₁" => IsOpenImmersion.lift (U₀).ι (c₀) (finiteRootSpatialChart_in_rootOpen R m a)

theorem finiteRootModificationRestrictIso : IsIso ((p₀) ∣_ (U₀)) := by
  apply euclideanBoundaryModification_iso
  intro x hx bad
  rw [Scheme.IdealSheafData.support_sup] at bad
  exact bad.2 hx

abbrev finiteRootModifiedSpatialChart : Spec (CommRingCat.of (A₀)) ⟶ M₀ := by
  let := finiteRootModificationRestrictIso R m r s
  exact (c₁) ≫ inv ((p₀) ∣_ (U₀)) ≫ ((p₀) ⁻¹ᵁ (U₀)).ι

instance isOpenImmersionFiniteRootModifiedChart : IsOpenImmersion (finiteRootModifiedSpatialChart R m a r s) := by
  let := finiteRootModificationRestrictIso R m r s
  have : IsOpenImmersion ((c₁) ≫ (U₀).ι) := by rw [IsOpenImmersion.lift_fac]; infer_instance
  have : IsOpenImmersion (c₁) := IsOpenImmersion.of_comp _ (U₀).ι
  unfold finiteRootModifiedSpatialChart
  infer_instance

@[reassoc] theorem finiteRootModifiedSpatialChart_over : finiteRootModifiedSpatialChart R m a r s ≫ (p₀) = (c₀) := by
  let := finiteRootModificationRestrictIso R m r s
  simp only [finiteRootModifiedSpatialChart,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,IsOpenImmersion.lift_fac]

variable [IsNoetherianRing R]

/-- Both immersions factor through the same unmodified finite-root open;
this identifies their schematic images on the indicated spatial chart. -/
theorem finiteRootModification_chart_ker (h : Polynomial (Poly R (m+1))) :
    (modifiedCoverImmersion R (m+1) r s h).ker.comap (finiteRootModifiedSpatialChart R m a r s) =
      (phaseCoverImmersion R (m+1) h).ker.comap (c₀) := by
  let := finiteRootModificationRestrictIso R m r s
  let i := IsOpenImmersion.lift (U₀).ι (phaseCoverImmersion R (m+1) h) (coverImmersion_rootChart R (m+1) h)
  let c := c₁
  let o := inv ((p₀) ∣_ (U₀)) ≫ ((p₀) ⁻¹ᵁ (U₀)).ι
  have : IsOpenImmersion o := by dsimp [o]; infer_instance
  have : QuasiCompact (i ≫ o) := quasiCompact_of_noetherianSpace_source _
  have : QuasiCompact (i ≫ (U₀).ι) := quasiCompact_of_noetherianSpace_source _
  have hi : i ≫ (U₀).ι = phaseCoverImmersion R (m+1) h := IsOpenImmersion.lift_fac _ _ _
  have hc : c ≫ (U₀).ι = (c₀) := IsOpenImmersion.lift_fac _ _ _
  change (i ≫ o).ker.comap (c ≫ o) = _
  rw [←hi,←hc,Scheme.IdealSheafData.comap_comp _ c o,Scheme.IdealSheafData.comap_comp _ c (U₀).ι,
    openKerRestriction i o,openKerRestriction i (U₀).ι]

variable [IsDomain R]
local notation "z₀" => (X (Fin.succ (0:Fin (m+1))) : A₀)

theorem finiteRootModifiedChartImageLocalized (F : Poly R (m+1)) (d q : ℕ) (deg : F.totalDegree ≤ d) :
    (modifiedCoverImmersion R (m+1) r s (finiteRootUnivariate F q)).ker.comap (finiteRootModifiedSpatialChart R m a r s) =
      affineBoundaryIdeal (localizedClosureIdeal (Ideal.span {finiteRootEquation a F d q}) (z₀)) := by
  rw [finiteRootModification_chart_ker,finiteRootChartImageLocalized R m a F d q deg]

end DimensionGrowth.WeilDeformation
