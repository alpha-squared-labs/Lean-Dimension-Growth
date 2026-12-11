/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseSmoothCover
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorShapiroDeck

/-! Compactification of a phase graph and finite base change of a cover
over that graph. The new boundary can be arbitrarily high-dimensional. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

/-- Close the graph in the product over the scalar field. Over the target
the closure is proper, and its open is the entire original source. -/
def compactifyPhaseGraph {U S Y : Scheme.{0}} [TopologicalSpace.NoetherianSpace U] (f : U ⟶ S)
    (M : TauCeti.Compactification f) (p : Y ⟶ S) (a : U ⟶ Y) (over : a ≫ p = f) :
    TauCeti.Compactification a := by
  let v := pullback.lift M.j a (M.obj.ι_π.trans over.symm)
  let l := pullback.fst M.p p
  let r := pullback.snd M.p p
  have left : v ≫ l = M.j := pullback.lift_fst ..
  have : IsImmersion (v ≫ l) := left ▸ inferInstance
  have : IsImmersion v := IsImmersion.of_comp v l
  have : QuasiCompact v := inferInstance
  exact TauCeti.Compactification.ofHom v.toImage (v.imageι ≫ r) (by
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]; exact pullback.lift_snd ..)

/-- A finite cover extended over a compactification of the target extends
over the compactified source graph by base change. The square over the open
is cartesian even where the extension ramifies on the boundary. -/
theorem finiteCover_overPhaseGraph {U V X Y Z : Scheme.{0}}
    {h : V ⟶ U} (j : U ⟶ X) [IsOpenImmersion j] (a : X ⟶ Y)
    (b : Z ⟶ Y) [IsFinite b] (v : V ⟶ Z) (sq : IsPullback v h b (j ≫ a)) :
    ∃ (W : Scheme.{0}) (i : V ⟶ W) (g : W ⟶ X), IsOpenImmersion i ∧ IsFinite g ∧ IsPullback h i j g := by
  let W := pullback b a
  let l := pullback.fst b a
  let g := pullback.snd b a
  let i := pullback.lift v (h ≫ j) (sq.w.trans (Category.assoc ..).symm)
  have left : i ≫ l = v := pullback.lift_fst ..
  have right : i ≫ g = h ≫ j := pullback.lift_snd ..
  have paste : IsPullback (i ≫ l) h b (j ≫ a) := left ▸ sq
  have cart : IsPullback i h g j := IsPullback.of_right paste right (IsPullback.of_hasPullback b a)
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) cart.flip inferInstance
  exact ⟨W,i,g,inferInstance,inferInstance,cart.flip⟩

end DimensionGrowth
