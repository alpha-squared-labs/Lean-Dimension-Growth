/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveLocalization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterTower

/-! Excision of a closed boundary on the entire integral coefficient diagram.
The comparison is natural in the coefficient sheaf, so it preserves all
changes of precision before inverse limit and character specialization. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {U V Z X : Scheme.{0}} (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ X) [IsOpenImmersion j]
local notation "M" => ModuleCat.{0} R
local notation "pb" v:arg => arithmeticPullback v (M)
local notation "res" v:arg => etaleModuleOpenRestriction v R
local notation "ex" v:arg => extensionByZero v R
local notation "H" q:arg => fourierModuleCohomologyFunctor X R q

private def sharedOpenRestrictionIso : (ex j) ⋙ (res (u ≫ j)) ≅ (pb u) := by
  let adj := extensionByZeroAdjunction (R := R) j
  have (F : ModSheaf V R) : IsIso (adj.unit.app F) := localizationUnitIso j F
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  let a := Functor.isoWhiskerLeft (ex j) (arithmeticPullbackOpenRestriction (M) (u ≫ j)).symm
  let b := Functor.isoWhiskerLeft (ex j) (arithmeticPullbackComp (M) u j)
  let c := Functor.isoWhiskerLeft (ex j) (arithmeticPullbackOpenRestriction (M) j)
  exact a ≪≫ b ≪≫ Functor.isoWhiskerRight (c ≪≫ (asIso adj.unit).symm) (pb u) ≪≫ (pb u).leftUnitor

variable {J : Type} [SmallCategory J] (D : J ⥤ ModSheaf V R)
    (i : Z ⟶ V) [IsClosedImmersion i] (p : X ⟶ Spec (.of K)) [IsProper p]
    (outside : Set.range i = (Set.range u)ᶜ) (d : ℕ) (dim : topologicalKrullDim Z ≤ d)
    (ann : ∀ t, ∃ a : ℕ, 2^a • 𝟙 (D.obj t) = 0) (q : ℕ) (high : 2*d < q)

/-- Removing a boundary of dimension at most d preserves the tower in degrees
at least 2d+2, even when its finite-level annihilating powers of two vary. -/
def compactTowerExciseBoundary :
    D ⋙ fourierCompactModuleFunctor j R (q+1) ≅
      (D ⋙ (pb u)) ⋙ fourierCompactModuleFunctor (u ≫ j) R (q+1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace V := j.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  let T := D ⋙ (ex j)
  let adj := extensionByZeroAdjunction (R := R) (u ≫ j)
  let co := Functor.whiskerRight (Functor.whiskerLeft T adj.counit) (H (q+1))
  have level (t : J) : IsIso (co.app t) := by
    obtain ⟨a,kill⟩ := ann t
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    apply interiorBoundary_localizationBijective_ofCompact u j i outside (D.obj t) q
    intro m hm
    have : (pb i).Additive := (pb i).additive_of_preserves_binary_products
    apply fourierCompactCohomology_above_dimension (i ≫ j).toImage ((i ≫ j).imageι ≫ p) _
      (coefficientAnnihilator_map (pb i) kill) dim
    rcases hm with rfl | eq
    · exact high
    · change m = q+1 at eq
      omega
  have : IsIso co := NatIso.isIso_of_isIso_app co
  exact (asIso co).symm ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (sharedOpenRestrictionIso (R := R) u j))
    (fourierCompactModuleFunctor (u ≫ j) R (q+1))

/-- The same comparison on the actual specialized inverse limits. -/
def compactSpecializationExciseBoundary [HasLimitsOfShape J (M)]
    {L : Type} [CommRing L] (χ : R →+* L) :
    (ModuleCat.extendScalars.{0,0,0} χ).obj (limit (D ⋙ fourierCompactModuleFunctor j R (q+1))) ≅
    (ModuleCat.extendScalars.{0,0,0} χ).obj (limit ((D ⋙ (pb u)) ⋙ fourierCompactModuleFunctor (u ≫ j) R (q+1))) :=
  (ModuleCat.extendScalars χ).mapIso (lim.mapIso (compactTowerExciseBoundary u j D i p outside d dim ann q high))

end DimensionGrowth.EndpointOrthogonality
