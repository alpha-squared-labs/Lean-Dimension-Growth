/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilDoubleInfinityDescent
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalDoubleBoundary

/-! A smooth boundary chart over the full coefficient scheme gives an
actual open neighborhood in the compactification over the parameter open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem terminalNeighborhoodLift {C B T : Scheme.{0}} (f : C ⟶ B) (O : B.Opens)
    (t : T ⟶ C) [IsOpenImmersion t] (g : T ⟶ B) (base : t ≫ f = g)
    (U : C.Opens) (W : T.Opens) (good : W ≤ g ⁻¹ᵁ O)
    (x : (pullback f O.ι : Scheme)) (y : T) (matchPoint : t y = pullback.fst f O.ι x) (mem : y ∈ W)
    (sm : smoothBoundarySums (W.ι ⁻¹ᵁ (t ⁻¹ᵁ U)) (W.ι ≫ g)) :
    ∃ (V : Scheme.{0}) (u : V ⟶ pullback f O.ι), IsOpenImmersion u ∧ x ∈ Set.range u ∧
      smoothBoundarySums (u ⁻¹ᵁ ((pullback.fst f O.ι) ⁻¹ᵁ U)) (u ≫ pullback.snd f O.ι) := by
  let q := W.ι ≫ t
  have range : Set.range (W.ι ≫ g) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p,rfl⟩
    exact good p.property
  let h := IsOpenImmersion.lift O.ι (W.ι ≫ g) range
  have square : q ≫ f = h ≫ O.ι := by rw [IsOpenImmersion.lift_fac]; simp [q,base]
  let u := pullback.lift q h square
  have first : u ≫ pullback.fst f O.ι = W.ι ≫ t := pullback.lift_fst ..
  have : IsOpenImmersion (u ≫ pullback.fst f O.ι) := by rw [first]; infer_instance
  have : IsOpenImmersion u := IsOpenImmersion.of_comp _ (pullback.fst f O.ι)
  refine ⟨_,u,inferInstance,⟨⟨y,mem⟩,?_⟩,?_⟩
  · apply (pullback.fst f O.ι).isOpenEmbedding.injective
    exact (congrArg (fun n : W.toScheme ⟶ C ↦ n ⟨y,mem⟩) first).trans matchPoint
  · rw [←Scheme.Hom.comp_preimage,first,Scheme.Hom.comp_preimage]
    apply smoothBoundarySums_of_comp_mono _ _ O.ι
    rw [Category.assoc,←pullback.condition,←Category.assoc u,first,Category.assoc,base]
    exact sm

end DimensionGrowth.WeilDeformation
