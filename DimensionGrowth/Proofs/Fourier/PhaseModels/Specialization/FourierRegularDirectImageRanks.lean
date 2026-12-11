/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckCompactRanks
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckCompactRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricDirectImageWeights

/-! With the original finite coefficients, the deck eigenspaces of the geometric
direct image on the punctured base are the weight spaces of the common compact cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped IntermediateField TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
  (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)
variable (S : Type) [Field S] [Finite S] [CharP S 2]
local notation "G" => Gal(C.N/RatFunc (Alg k))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "V" => (finiteEtaleToEtale (U)).obj B.cover
local notation "M" => ModuleCat.{0} S
local notation "L" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "Hc" => fourierCompactModuleFunctor D.u S 1
local instance regularDirectBinaryAlgebra : Algebra (ZMod 2) S := (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local instance regularDirectFinitePunctures : Finite {x : Z.Vb // x ∉ Set.range Z.j} := Z.finite_compl.to_subtype

namespace SubgroupPermutationCover
local notation "a₀" g:arg => regularOpenDeck D C B g
local notation "b₀" g:arg => regularCompactDeck D C B Z g
local notation "chart" g:arg => (regularCompactDeck_chart D C B Z g).symm
local notation "pres" g:arg => regularCompactDeck_preserves D C B Z g
local notation "binaryOp" g:arg => (compactBinaryDeckEnd Z.j (b₀ g) (pres g)).baseChange S

theorem regularOpenDeck_over (g : G) : (a₀ g).hom ≫ B.cover.hom = B.cover.hom :=
  MorphismProperty.Over.w (regularOpenAction D C B g).asHom

local notation "deck" g:arg => schemeConstantDeck (V) S (a₀ g) (regularOpenDeck_over D C B g)
local notation "directOp" g:arg => ((Hc).map (deck g)).hom

/-- Every weight space on the actual finite direct image of the constant sheaf
over the punctured base is linearly equivalent to the weight space on the
binary compact first cohomology of the original proper covering curve. -/
def regularDirectImageEigenEquiv (g : G) (z : S) :
    Module.End.eigenspace (directOp g) z ≃ₗ[S] Module.End.eigenspace (binaryOp g) z :=
  geometricDirectImageEigenEquiv (V) D.u Z.j Z.fb Z.isPullback.flip (a₀ g) (b₀ g) (chart g)
    (regularOpenDeck_over D C B g) (regularCompactDeck_over D C B Z g) S (pres g) z

/-- On the base itself, equal-order primitive weights of any nontrivial odd
cyclic deck element have equal compact first rank with the given finite field. -/
theorem regularDirectImageCyclotomicRanks [NeZero (2 : Alg k)] (g : G) (hm : 1 < orderOf g)
    (odd : Odd (orderOf g)) {n : ℕ} (hn : 0 < n) (dvd : n ∣ orderOf g)
    {x y : S} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    finrank S (Module.End.eigenspace (directOp g) x) = finrank S (Module.End.eigenspace (directOp g) y) := by
  obtain ⟨Z⟩ := B.hasCompactification D C ⊥
  exact (regularDirectImageEigenEquiv D C B Z S g x).finrank_eq.trans
    ((regularCompactCyclotomicRanks D C B Z g hm odd hn dvd hx hy).trans
      (regularDirectImageEigenEquiv D C B Z S g y).finrank_eq.symm)

end SubgroupPermutationCover
end DimensionGrowth.Fourier
