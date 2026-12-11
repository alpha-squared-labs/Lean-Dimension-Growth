/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotOpen
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotBoundary

/-! Compute each open term in the successive localization sequences using
compact cohomology of the restricted original coefficient diagram. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z V X : Scheme.{0}} (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact (i ≫ j)] (prior : List V.Opens)
    (locus : ∀ v : V, v ∈ Set.range i ↔ ∀ P ∈ prior, v ∉ P) (O : V.Opens)
    {R : Type} [CommRing R] {J : Type} [SmallCategory J] (F : J ⥤ ModSheaf V R)
local notation "M" => ModuleCat.{0} R
local notation "res" g:arg => etaleModuleOpenRestriction g R
local notation "ext" g:arg => extensionByZero g R
local notation "pb" g:arg => arithmeticPullback g (M)
local notation "a" => (i ⁻¹ᵁ O).ι
local notation "A" => j ''ᵁ O
local notation "h" => i ≫ j
local notation "t" => (h).toImage
local notation "e" => (h).imageι
local notation "q" => (a) ≫ (t)
local notation "v" => (i ∣_ O) ≫ (j.isoImage O).hom
local notation "Q" => orderedBoundaryDiagram (prior.map (fun P ↦ j ''ᵁ P)) (F ⋙ ext j)

private def restrictSharedPivot {U S T : Scheme.{0}} (u : U ⟶ S) (b : S ⟶ T)
    [IsOpenImmersion u] [IsOpenImmersion b] (R : Type) [CommRing R] :
    extensionByZero b R ⋙ etaleModuleOpenRestriction (u ≫ b) R ≅ arithmeticPullback u (ModuleCat.{0} R) := by
  let η := (extensionByZeroAdjunction (R := R) b).unit
  have (G : ModSheaf S R) : IsIso (η.app G) := localizationUnitIso b G
  have := NatIso.isIso_of_isIso_app η
  exact Functor.isoWhiskerLeft _ ((arithmeticPullbackOpenRestriction (ModuleCat.{0} R) (u ≫ b)).symm ≪≫ arithmeticPullbackComp _ u b) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) b) ≪≫ (asIso η).symm) _

/-- The next open part of the actual iterated boundary, in any degree and at
every coefficient simultaneously, is the compact diagram on the pivot stratum. -/
@[no_expose] def schematicPivotStratumCohomology (d : ℕ) :
    ((Q) ⋙ res (A).ι ⋙ ext (A).ι) ⋙ fourierModuleCohomologyFunctor X R d ≅
      (F ⋙ pb ((a) ≫ i)) ⋙ fourierCompactModuleFunctor (q) R d := by
  let H := fourierModuleCohomologyFunctor X R d
  let D := F ⋙ pb i
  let G := D ⋙ ext (t)
  have sq := schematicPivotOpenSquare i j O
  let cut := res (A).ι ⋙ ext (A).ι
  let cl := schematicPivotBoundary i j prior locus F
  let commute : push (e) R ⋙ cut ≅ (res (q) ⋙ ext (q)) ⋙ push (e) R :=
    Functor.isoWhiskerRight (directImageOpenRestriction (R := R) sq) (ext (A).ι) ≪≫
      Functor.isoWhiskerLeft (res (q)) (properDirectImageExtensionByZero (R := R) sq)
  let restr : G ⋙ res (q) ≅ F ⋙ pb ((a) ≫ i) :=
    Functor.isoWhiskerLeft D (restrictSharedPivot (a) (t) R) ≪≫
      Functor.isoWhiskerLeft F (arithmeticPullbackComp (M) (a) i).symm
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight cl cut ≪≫ Functor.isoWhiskerLeft G commute) H ≪≫
    Functor.isoWhiskerLeft ((G ⋙ res (q)) ⋙ ext (q)) (finiteImageModuleCohomology (e) R d) ≪≫
    Functor.isoWhiskerRight restr (fourierCompactModuleFunctor (q) R d)

end DimensionGrowth.EndpointOrthogonality
