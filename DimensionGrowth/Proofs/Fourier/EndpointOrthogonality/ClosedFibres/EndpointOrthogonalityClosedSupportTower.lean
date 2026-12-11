/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityNoetherianIncidenceCut
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedClosedCompact

/-! Compute the top compact comparison on a closed support
even when the containing incidence scheme has further components. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K R : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)] [CommRing R]
    {X Z : Scheme.{0}} {J : Type} [SmallCategory J]
local notation "pb" v:arg => arithmeticPullback v (ModuleCat.{0} R)

/-- The comparison is induced on every coefficient diagram of bounded
two-primary exponent at each individual level. The cohomological cutoff
depends only on the dimension of the supporting subscheme. -/
theorem compactTower_compareCuts_onClosedSupport (A B : OpenClosedCut X)
    (same : A.support = B.support) (D : J ⥤ ModSheaf X R)
    (ann : ∀ s, ∃ power : ℕ, 2^power • 𝟙 (D.obj s) = 0)
    (f : X ⟶ Spec (.of K)) [QuasiCompact f] (C : CompactificationOf (Over.mk f))
    (c : Z ⟶ X) [IsClosedImmersion c] (inside : B.support ⊆ Set.range c.base)
    (d : ℕ) (dim : topologicalKrullDim Z ≤ (d+1 : ℕ)) (q : ℕ) (high : 2*d+1 < q) :
    Nonempty ((D ⋙ A.selector R) ⋙ fourierCompactModuleFunctor C.immersion R q ≅
      (D ⋙ B.selector R) ⋙ fourierCompactModuleFunctor C.immersion R q) := by
  have eq : (A.pull c).support = (B.pull c).support := by simp only [OpenClosedCut.support_pull,same]
  let C' := C.restrictClosed c
  have : IsLocallyNoetherian C'.space := LocallyOfFiniteType.isLocallyNoetherian C'.toBase
  have : CompactSpace C'.space := QuasiCompact.compactSpace_of_compactSpace C'.toBase
  have : IsNoetherian C'.space := {}
  have : TopologicalSpace.NoetherianSpace Z := C'.immersion.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨W,I,out,dimI,agree⟩ := noetherianCut_commonOpen (A.pull c) (B.pull c) eq d dim
  let H := fourierCompactModuleFunctor C'.immersion R q
  let close (T : OpenClosedCut X) (sub : T.support ⊆ Set.range c.base) :=
    Fourier.selectedClosedCompactIso c T sub D f C q ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (T.selectorBaseChange c R)) H
  have : (pb c).Additive := (pb c).additive_of_preserves_binary_products
  let cmp := compactTower_compareCuts (A.pull c) (B.pull c) (D ⋙ pb c) W.ι I.subschemeι
    C'.immersion C'.toBase out d dimI
    (fun s ↦ (ann s).imp (fun _ kill ↦ coefficientAnnihilator_map (pb c) kill)) (agree R).some q high
  exact ⟨close A (same.symm ▸ inside) ≪≫ cmp ≪≫ (close B inside).symm⟩

end DimensionGrowth.EndpointOrthogonality
