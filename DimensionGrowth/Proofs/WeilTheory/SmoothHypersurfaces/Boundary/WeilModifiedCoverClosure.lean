/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilProjectiveCoverClosure
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryModification
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBihomogeneousPhaseEquation

/-! The specified ambient modification of `ℙ¹` over `ℙⁿ` and the closure
of the original affine Artin–Schreier cover in it. The centre uses the
reduced spatial and root hyperplanes at infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier
open scoped AlgebraicGeometry
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (n : ℕ)
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver n (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "U₀" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "D₀" => Scheme.IdealSheafData.vanishingIdeal (((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart n (S₀) 0).compl
local notation "H₀" => Scheme.IdealSheafData.vanishingIdeal (U₀).compl

/-- The global proper modification corresponding to the two pole orders. -/
abbrev phaseModifiedAmbient (d q : ℕ) : Over (W₀) :=
  euclideanBoundaryModification (W₀) (D₀) (H₀) d q

variable (d q : ℕ)
local notation "p₀" => (phaseModifiedAmbient R n d q).hom
local instance : IsIso ((p₀) ∣_ (U₀)) := by
  apply euclideanBoundaryModification_iso
  intro x hx bad
  rw [Scheme.IdealSheafData.support_sup] at bad
  have v := bad.2
  exact v hx

theorem coverImmersion_rootChart (h : Polynomial (Poly R n)) :
    Set.range (phaseCoverImmersion R n h) ⊆ Set.range (U₀).ι := by
  rw [Scheme.Opens.range_ι,← projectiveSpaceOver.range_affineChart 1 0 (finSuccAboveEquiv 0) (P₀)]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

/-- The original affine cover lifts through the specified blowups, which
are isomorphisms over the root's finite chart. -/
def modifiedCoverImmersion (h : Polynomial (Poly R n)) :
    Spec (.of (AdjoinRoot h)) ⟶ (phaseModifiedAmbient R n d q).left :=
  IsOpenImmersion.lift (U₀).ι (phaseCoverImmersion R n h) (coverImmersion_rootChart R n h) ≫
    inv ((p₀) ∣_ (U₀)) ≫ ((p₀) ⁻¹ᵁ (U₀)).ι

@[reassoc] theorem modifiedCoverImmersion_comp (h : Polynomial (Poly R n)) :
    modifiedCoverImmersion R n d q h ≫ (p₀) = phaseCoverImmersion R n h := by
  simp only [modifiedCoverImmersion,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,IsOpenImmersion.lift_fac]

instance (h : Polynomial (Poly R n)) : IsImmersion (modifiedCoverImmersion R n d q h) := by
  have : IsImmersion (modifiedCoverImmersion R n d q h ≫ (p₀)) := by rw [modifiedCoverImmersion_comp]; infer_instance
  exact IsImmersion.of_comp _ (p₀)

/-- The closure in the resolved ambient is an actual compactification over
the coefficient ring of the original cover. -/
def modifiedCoverCompactification [IsNoetherianRing R] (h : Polynomial (Poly R n)) : CompactificationOf
    (Over.mk (Spec.algebraMap (Poly R n) (AdjoinRoot h) ≫ Spec.algebraMap R (Poly R n))) := by
  let i := modifiedCoverImmersion R n d q h
  let g := i.imageι ≫ (p₀) ≫ ((W₀) ↘ (P₀)) ≫ ((P₀) ↘ (S₀))
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source _
  have f : IsProper ((P₀) ↘ (S₀)) := isProper_projectiveSpaceOver _ _
  have t : IsProper ((W₀) ↘ (P₀)) := isProper_projectiveSpaceOver _ _
  have : LocallyOfFiniteType ((P₀) ↘ (S₀)) := f.toLocallyOfFiniteType
  have : IsLocallyNoetherian (P₀) := LocallyOfFiniteType.isLocallyNoetherian ((P₀) ↘ (S₀))
  have : LocallyOfFiniteType ((W₀) ↘ (P₀)) := t.toLocallyOfFiniteType
  have : IsLocallyNoetherian (W₀) := LocallyOfFiniteType.isLocallyNoetherian ((W₀) ↘ (P₀))
  have : IsProper (p₀) := euclideanBoundaryModification_proper _ _ _ _ _
  have eq : i.toImage ≫ g = Spec.algebraMap (Poly R n) (AdjoinRoot h) ≫ Spec.algebraMap R (Poly R n) := by
    rw [show i.toImage ≫ g = i ≫ _ ≫ _ ≫ _ from i.toImage_imageι_assoc _]
    exact (modifiedCoverImmersion_comp_assoc R n d q h _).trans (phaseCoverImmersion_over R n h)
  exact ⟨StructuredArrow.mk (Over.homMk (V := Over.mk g) i.toImage eq),
    inferInstanceAs (IsOpenImmersion i.toImage), inferInstanceAs (IsProper (_ ≫ _ ≫ _ ≫ _))⟩

/-- Base change from the full coefficient ring to the smooth parameter
open gives the compactification of the precise cover appearing in the
WEIL1 local constancy theorem. -/
def universalModifiedCompactification (k : Type) [Field k] [Fintype k] (m b : ℕ) :
    CompactificationOf (Over.mk (universalOpenCoverFamily k m b)) := by
  let R' := CoeffRing k (m+1) (b+1)
  let A' := Poly R' (m+1)
  let F := universalPhase k (m+1) (b+1)
  let g := Spec.algebraMap R' A'
  let u := (parameterOpen k m b).ι
  let e := coverHom k A' F
  let j := modifiedCoverCompactification R' (m+1) (b+1) (Fintype.card k) (poly k F)
  exact j.baseChange ((IsPullback.of_hasPullback e (pullback.fst g u)).paste_vert (IsPullback.of_hasPullback g u))

end DimensionGrowth.WeilDeformation
