/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.PositiveRankSurjectivity
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Splitting off one affine coordinate of a pure smooth family. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On an affine neighbourhood of the generic point a smooth morphism of
relative dimension r + 1 factors through the relative affine line by a
dominant smooth morphism of relative dimension r. -/
theorem exists_dominant_smoothCoordinate {X S : Scheme.{0}} [IsIntegral X] [IsIntegral S]
    (r : ℕ) (f : X ⟶ S) [SmoothOfRelativeDimension (r + 1) f] :
    ∃ O : X.Opens, IsAffineOpen O ∧ (O : Set X).Nonempty ∧
      ∃ g : O.toScheme ⟶ 𝔸(ULift (Fin 1); S),
        SmoothOfRelativeDimension r g ∧ IsDominant g ∧ g ≫ 𝔸(ULift (Fin 1); S) ↘ S = O.ι ≫ f := by
  obtain ⟨O, aff, mem, t, et, fac⟩ :=
    SmoothOfRelativeDimension.exists_etale_affineSpace f (r + 1) (genericPoint X)
  have : Nonempty O.toScheme := ⟨⟨_, mem⟩⟩
  let L := 𝔸(ULift (Fin 1); S)
  let e := Stacks.Chow.affineSpaceSuccIso S r
  let p := 𝔸(ULift (Fin r); L) ↘ L
  let g := (t ≫ e.hom) ≫ p
  have : Etale (t ≫ e.hom) := inferInstanceAs (Etale (t ≫ (Stacks.Chow.affineSpaceSuccIso S r).hom))
  have : SmoothOfRelativeDimension r p := AffineSpace.smoothOfRelativeDimension_fin r
  have sm : SmoothOfRelativeDimension r g := SmoothOfRelativeDimension.etale_comp r (t ≫ e.hom) p
  have : Smooth g := SmoothOfRelativeDimension.smooth r g
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  have dom : IsDominant g := ⟨g.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  refine ⟨O, aff, ⟨_, mem⟩, g, sm, dom, ?_⟩
  simpa only [g,e,p,L,Category.assoc,Stacks.Chow.affineSpaceSuccIso_hom_over] using
    (show t ≫ 𝔸(ULift (Fin (r + 1)); S) ↘ S = O.ι ≫ f from fac)

end DimensionGrowth.Fourier
