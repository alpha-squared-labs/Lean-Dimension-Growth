/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveFiniteBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointCharacterPullback

/-! Removing finitely many points in the interior of an arbitrary compactification.
The boundary of the compactification itself can be arbitrary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] {U V X : Scheme.{0}}
    (u : U ⟶ V) (j : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion j]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "M" => ModuleCat.{0} R
local notation "res" v:arg => etaleModuleOpenRestriction v R

/-- The original coefficient sheaf on the smaller open after extending from the larger. -/
def sharedOpen_restrictExtension (F : Sheaf V.smallEtaleTopology M) :
    (res (u ≫ j)).obj ((extensionByZero j R).obj F) ≅ (arithmeticPullback u M).obj F :=
  ((arithmeticPullbackOpenRestriction M (u ≫ j)).app _).symm ≪≫
    (arithmeticPullbackComp M u j).app _ ≪≫ (arithmeticPullback u M).mapIso
      ((arithmeticPullbackOpenRestriction M j).app _ ≪≫ (restrictionIso j F).symm)

include f in
/-- Excision of a finite set on the original open curve in degrees at least two. -/
def compactCohomology_cofiniteInterior [Finite {v : V // v ∉ Set.range u}]
    (F : Sheaf V.smallEtaleTopology M) (d : ℕ) :
    compactCohomology j F (d+2) ≃+ compactCohomology (u ≫ j) ((arithmeticPullback u M).obj F) (d+2) := by
  let T : Set V := (Set.range u)ᶜ
  let Z : Set X := j '' T
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace (j ≫ f)
  have closed : IsClosed T := u.isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace T := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  have : Finite T := inferInstanceAs (Finite {v : V // v ∉ Set.range u})
  have : Finite Z := ((Set.finite_coe_iff.mp ‹Finite T›).image j).to_subtype
  have points (x : Z) : IsClosed {(x : X)} := by
    obtain ⟨v,hv,eq⟩ := x.property
    rw [← eq]
    apply j.closedPoints_subset_preimage_closedPoints
    change IsClosed {v}
    simpa only [Set.image_singleton] using
      closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := (⟨v,hv⟩ : T)))
  let G := (extensionByZero j R).obj F
  have support (x : X) (outside : x ∉ Set.range (u ≫ j)) (nz : x ∉ Z) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G) := by
    apply extensionByZero_boundary j F x
    rintro ⟨v,rfl⟩
    exact nz ⟨v,fun ⟨a,ha⟩ ↦ outside ⟨a,congrArg j ha⟩,rfl⟩
  let e := finiteSupport_compactModuleEquiv (u ≫ j) f G Z points support d
  let H := extensionByZero (u ≫ j) R ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology (d+2)
  exact e.symm.trans (H.mapIso (sharedOpen_restrictExtension u j F)).addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleCompactSections
