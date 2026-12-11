/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseChartImage

/-! The actual immersion whose schematic image defines the Katz–Deligne
compactification factors as its original affine hypersurface in the
lifted finite spatial and root chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (n d q : ℕ)
local notation "T₀" => Poly R n
local notation "P₀" => projectiveSpaceOver n (Spec (CommRingCat.of R))
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "U₀" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "p₀" => (phaseModifiedAmbient R n d q).hom
local notation "c₀" => biprojectiveChart R n 0 0
local notation "A₀" => Poly (T₀) 1
local notation "M₀" => (phaseModifiedAmbient R n d q).left

theorem finiteChartInRootOpen : Set.range (c₀) ⊆ Set.range (U₀).ι := by
  rw [Scheme.Opens.range_ι,← projectiveSpaceOver.range_affineChart 1 0 (finSuccAboveEquiv 0) (P₀)]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

local instance finiteRootRestriction : IsIso ((p₀) ∣_ (U₀)) := by
  apply euclideanBoundaryModification_iso
  intro x hx bad
  rw [Scheme.IdealSheafData.support_sup] at bad
  exact bad.2 hx

def modifiedFinitePhaseChart : Spec (CommRingCat.of (A₀)) ⟶ M₀ :=
  IsOpenImmersion.lift (U₀).ι (c₀) (finiteChartInRootOpen R n) ≫ inv ((p₀) ∣_ (U₀)) ≫ ((p₀) ⁻¹ᵁ (U₀)).ι

instance : IsOpenImmersion (modifiedFinitePhaseChart R n d q) := by
  have : IsOpenImmersion (IsOpenImmersion.lift (U₀).ι (c₀) (finiteChartInRootOpen R n)) :=
    by
      have : IsOpenImmersion (IsOpenImmersion.lift (U₀).ι (c₀) (finiteChartInRootOpen R n) ≫ (U₀).ι) := by
        rw [IsOpenImmersion.lift_fac]; infer_instance
      exact IsOpenImmersion.of_comp _ (U₀).ι
  unfold modifiedFinitePhaseChart
  infer_instance

@[reassoc] theorem modifiedFinitePhaseChart_over : modifiedFinitePhaseChart R n d q ≫ (p₀) = c₀ := by
  simp only [modifiedFinitePhaseChart,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,IsOpenImmersion.lift_fac]

theorem modifiedCoverImmersion_factor (h : Polynomial (T₀)) :
    modifiedCoverImmersion R n d q h = phaseClosedEmbedding h ≫ modifiedFinitePhaseChart R n d q := by
  let L := IsOpenImmersion.lift (U₀).ι (c₀) (finiteChartInRootOpen R n)
  let L' := IsOpenImmersion.lift (U₀).ι (phaseCoverImmersion R n h) (coverImmersion_rootChart R n h)
  have same : phaseClosedEmbedding h ≫ L = L' := by
    apply (cancel_mono (U₀).ι).mp
    dsimp only [L,L']
    rw [Category.assoc,IsOpenImmersion.lift_fac,IsOpenImmersion.lift_fac]
  change L' ≫ inv ((p₀) ∣_ (U₀)) ≫ _ = phaseClosedEmbedding h ≫ L ≫ inv ((p₀) ∣_ (U₀)) ≫ _
  rw [← same,Category.assoc]

theorem modifiedFinitePhaseChart_range :
    (modifiedFinitePhaseChart R n d q).opensRange = (p₀) ⁻¹ᵁ (c₀).opensRange := by
  ext x
  change (∃ y, modifiedFinitePhaseChart R n d q y = x) ↔ ∃ y, (c₀) y = (p₀) x
  have comm := modifiedFinitePhaseChart_over R n d q
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,congrArg (fun m : _ ⟶ W₀ ↦ m y) comm.symm⟩
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    have hx : (p₀) x ∈ U₀ := by
      obtain ⟨v,hv⟩ := finiteChartInRootOpen R n ⟨y,hy⟩
      exact hv ▸ v.2
    let z : (p₀) ⁻¹ᵁ (U₀) := ⟨x,hx⟩
    let z' := inv ((p₀) ∣_ (U₀)) (IsOpenImmersion.lift (U₀).ι (c₀) (finiteChartInRootOpen R n) y)
    change ((p₀) ⁻¹ᵁ (U₀)).ι z' = ((p₀) ⁻¹ᵁ (U₀)).ι z
    apply congrArg _
    apply ((p₀) ∣_ (U₀)).homeomorph.injective
    apply Subtype.ext
    change (((p₀) ∣_ (U₀)) z').val = (((p₀) ∣_ (U₀)) z).val
    rw [morphismRestrict_base_coe,morphismRestrict_base_coe]
    change ((modifiedFinitePhaseChart R n d q) ≫ (p₀)) y = (p₀) x
    rwa [comm]

theorem phaseClosedEquation (h : Polynomial (T₀)) :
    (phaseClosedEmbedding h).ker = affineBoundaryIdeal (Ideal.span {(uniqueAlgEquiv (T₀) (Fin 1)).symm h}) := by
  rw [affineBoundaryIdeal_ker]
  apply congrArg affineBoundaryIdeal
  ext t
  let e := uniqueAlgEquiv (T₀) (Fin 1)
  change AdjoinRoot.mk h (e t) = 0 ↔ t ∈ Ideal.span {e.symm h}
  rw [AdjoinRoot.mk_eq_zero,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,eq⟩
    exact ⟨e.symm a, by simpa only [map_mul,AlgEquiv.symm_apply_apply] using congrArg e.symm eq⟩
  · rintro ⟨a,rfl⟩
    exact ⟨e a, by rw [map_mul,AlgEquiv.apply_symm_apply]⟩

end DimensionGrowth.WeilDeformation
