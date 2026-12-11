/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityBoundaryTowerExcision
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange

/-! A comparison of two prescribed open/closed trees on a common open
induces a comparison of the entire compact tower above the boundary range. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {U V Z X : Scheme.{0}} {J : Type} [SmallCategory J]
    (A B : OpenClosedCut V) (D : J ⥤ ModSheaf V R)
    (u : U ⟶ V) [IsOpenImmersion u] (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]

/-- The boundary dimension is measured on this single common presentation.
A comparison of the two restricted selectors is natural in all precision maps. -/
def compactTower_compareCuts (outside : Set.range i = (Set.range u)ᶜ) (d : ℕ)
    (dim : topologicalKrullDim Z ≤ d) (ann : ∀ t, ∃ a : ℕ, 2^a • 𝟙 (D.obj t) = 0)
    (openIso : (A.pull u).selector R ≅ (B.pull u).selector R) (q : ℕ) (high : 2*d+1 < q) :
    (D ⋙ A.selector R) ⋙ fourierCompactModuleFunctor j R q ≅
      (D ⋙ B.selector R) ⋙ fourierCompactModuleFunctor j R q := by
  cases q with
  | zero => omega
  | succ r =>
    let cmp (T : OpenClosedCut V) :=
      compactTowerExciseBoundary u j (D ⋙ T.selector R) i p outside d dim
        (fun t ↦ (ann t).imp (fun a kill ↦ coefficientAnnihilator_map (T.selector R) kill)) r (by omega)
    let mid := A.selectorBaseChange u R ≪≫ Functor.isoWhiskerLeft _ openIso ≪≫ (B.selectorBaseChange u R).symm
    exact cmp A ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft D mid) _ ≪≫ (cmp B).symm

end DimensionGrowth.EndpointOrthogonality
