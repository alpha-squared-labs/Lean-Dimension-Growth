/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityBoundaryTowerSurjection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceCutBoundary
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactExternalProduct

/-! One-sided compact rank comparison for two selectors which agree on
an open, when the smaller selector has no stalk on its complement. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K] [NeZero (2:K)]
    {U V Z X : Scheme.{0}} (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ X) [IsOpenImmersion j]
local notation "M" => ModuleCat.{0} R
local notation "pb" f:arg => arithmeticPullback f (M)
local notation "ex" f:arg => extensionByZero f R
local notation "res" f:arg => etaleModuleOpenRestriction f R
variable (A B : OpenClosedCut V) (D : ℕᵒᵖ ⥤ ModSheaf V R)

private def supportedOpenTower (inside : B.support⊆Set.range u) (q : ℕ) :
    (D ⋙ B.selector R) ⋙ fourierCompactModuleFunctor j R q ≅
      ((D ⋙ B.selector R) ⋙ pb u) ⋙ fourierCompactModuleFunctor (u ≫ j) R q := by
  let T := D ⋙ B.selector R
  let adj := extensionByZeroAdjunction (R:=R) u
  let a := Functor.whiskerLeft T adj.counit
  have : ∀ t : ℕᵒᵖ, IsIso (a.app t) := by
    intro t
    apply localization_counit_isIso_of_zero_outside u
    intro x out
    apply ((B.selector_stalks R (D.obj t)) _ (geometricPoint x)).2
    rw [geometricPoint_image]
    exact fun h ↦ out (inside h)
  have : IsIso a := NatIso.isIso_of_isIso_app a
  let c := Functor.isoWhiskerLeft (res u) (compactOpenExtensionComp u j R) ≪≫
    Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (M) u).symm (ex (u ≫ j))
  let H := fourierModuleCohomologyFunctor X R q
  exact Functor.isoWhiskerRight (asIso a).symm (fourierCompactModuleFunctor j R q) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft T c) H

/-- A closed complement of dimension d can be retained by the larger
selector. Every compact class in degree greater than 2d then comes from
the smaller selector, compatibly at all finite levels. -/
theorem compactOpenCut_surjection (i : Z ⟶ V) [IsClosedImmersion i] (p : X ⟶ Spec (.of K)) [IsProper p]
    (out : Set.range i = (Set.range u)ᶜ) (d q : ℕ) (dim : topologicalKrullDim Z ≤ d) (hi : 2*d < q)
    (ann : ∀ t, ∃ a : ℕ, 2^a • 𝟙 (D.obj t) = 0) (inside : B.support⊆Set.range u)
    (agree : (A.pull u).selector R ≅ (B.pull u).selector R)
    (finite : ∀ t,Finite (((D ⋙ B.selector R) ⋙ fourierCompactModuleFunctor j R q).obj t)) :
    ∃ φ : limit ((D ⋙ B.selector R) ⋙ fourierCompactModuleFunctor j R q) ⟶
      limit ((D ⋙ A.selector R) ⋙ fourierCompactModuleFunctor j R q),Function.Surjective φ := by
  let mid := B.selectorBaseChange u R ≪≫ Functor.isoWhiskerLeft _ agree.symm ≪≫ (A.selectorBaseChange u R).symm
  let e := supportedOpenTower u j B D inside q ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft D mid)
    (fourierCompactModuleFunctor (u ≫ j) R q)
  have fin (t) := @Finite.of_equiv _ _ (finite t) (e.app t).toLinearEquiv.toEquiv
  obtain ⟨g,onto⟩ := compactOpen_surjection u j (D ⋙ A.selector R) i p out d q dim
    (fun t ↦ (ann t).imp (fun a h ↦ coefficientAnnihilator_map (A.selector R) h)) hi fin
  exact ⟨(lim.mapIso e).hom ≫ g,onto.comp (lim.mapIso e).toLinearEquiv.surjective⟩

end DimensionGrowth.EndpointOrthogonality
