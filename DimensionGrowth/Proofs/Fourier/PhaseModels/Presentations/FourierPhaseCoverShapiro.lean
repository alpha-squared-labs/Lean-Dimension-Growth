/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseCoverCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact

/-! The cohomology of a regular character at every binary precision on the
original chart is the ordinary compact cohomology of its full additive cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [IsDomain A] [Algebra k A] (r : A)
  {X W : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
  (i : Spec (.of (Cover k r)) ⟶ W) [IsOpenImmersion i] (g : W ⟶ X) [IsFinite g]
  (sq : IsPullback (Spec.algebraMap A (Cover k r)) i j g)
abbrev fourierCoverUnit (k : Type) [Field k] [Fintype k] {A : Type} [CommRing A] (r : A) (R : Type) [CommRing R] :=
  (constantSheaf (Spec (.of (Cover k r))).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)

include sq

/-- Compact Shapiro for the original regular character, in arbitrary
dimension and degree. Finiteness is required only of the map of models. -/
def fourierPhase_compactShapiro (n d : ℕ) :
    topTwistAdicLevel (k := k) r j n d ≃+ compactCohomology i (fourierCoverUnit k r (ZMod (2^n))) d := by
  let R := ZMod (2^n)
  let et := (finiteEtale_fibre k A r).1
  let V := siteObject k r et
  let basis := (finiteEtale_fibre k A r).2.some
  have : Module.Finite A (Cover k r) := Module.Finite.of_basis basis
  have : IsFinite V.hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let split := finiteEtaleBasisSheets et basis
  let sur := split.choose_spec.choose_spec.choose
  let sheet := split.choose_spec.choose_spec.choose_spec.choose
  let enum := split.choose_spec.choose_spec.choose_spec.choose_spec
  let L := fourierCoverUnit k r R
  let cmp := (extensionByZero j R).mapIso (permutationSchemeDirectImageIso V R sur sheet enum) ≪≫
    properDirectImageExtensionByZeroIso sq L
  let H := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology d
  exact (compactRestrictionCohomologyEquiv j (algebraMap R (Level k n)) (regularCharacterSheafIso r et R) d).trans
    (((H.mapIso cmp).addCommGroupIsoToAddEquiv).trans
      (finiteDirectImageCohomology g (EtaleBaseChange.finite_coverLiftNeighborhoods g) (compactAbelianSheaf i L) d))

/-- It suffices to compute cyclic *constant* groups on the actual additive
cover, with no need to identify the actions on the chosen generators. -/
theorem fourierPhase_specialize_of_coverDegree (d : ℕ)
    (degree : ∀ n, Nonempty (compactCohomology i (fourierCoverUnit k r (ZMod (2^n))) d ≃+ ZMod (2^n)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j d))) :=
  fourierAdic_specialize_of_cyclic r j d (fun n ↦ ⟨(fourierPhase_compactShapiro r j i g sq n d).trans (degree n).some⟩) odd ι ψ nt

end DimensionGrowth
