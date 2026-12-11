/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverDeck
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationEuler
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactSubgroupRanks
import StacksFrontier.AlgebraicGeometry.LimitApproxFunctor.Stage

/-! The actual action of the common Galois group on the smooth compactification
of its regular cover and the resulting equality of compact character ranks. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Curves
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier Stacks.EtaleCohomology
open Stacks.AlgebraicGeometry.ProjPolyChart
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "K₀" => Alg k
local notation "G" => Gal(C.N/RatFunc (K₀))
local notation "f₀" => projToSpecCoeff (K₀) 1
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)
local instance regularDeckOpenConnected : ConnectedSpace B.cover.left := B.connected
local instance regularDeckOpenFunctorConnected : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance regularDeckBaseProper : IsProper (f₀) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _

namespace SubgroupPermutationCover
local notation "openAct" => regularOpenAction D C B
local notation "forgetCover" => MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _

private def extendRegularEnd : CategoryTheory.End B.cover →* CategoryTheory.End Z.Vb where
  toFun a := .of (Z.extend (D.u ≫ (f₀)) rfl a.asHom.left (MorphismProperty.Over.w a.asHom))
  map_one' := CategoryTheory.End.ext (Z.extend_id (D.u ≫ (f₀)) rfl)
  map_mul' a b := CategoryTheory.End.ext (Z.extend_comp (D.u ≫ (f₀)) rfl b.asHom.left a.asHom.left
    (MorphismProperty.Over.w _) (MorphismProperty.Over.w _))

/-- Action of the original common finite quotient by deck maps of any of its
smooth proper compactifications. The action is defined on the entire group. -/
def regularCompactAction : (G) →* CategoryTheory.End Z.Vb :=
  (extendRegularEnd D C B Z).comp (openAct)

local notation "compactAct" => regularCompactAction D C B Z

/-- Scheme automorphism on the original finite étale regular cover. -/
def regularOpenDeck (g : G) : B.cover.left ≅ B.cover.left :=
  (forgetCover).mapIso ((Aut.unitsEndEquivAut B.cover) ((openAct).toHomUnits g)).asIso

/-- Scheme automorphism on the smooth proper covering curve. -/
def regularCompactDeck (g : G) : Z.Vb ≅ Z.Vb :=
  ((Aut.unitsEndEquivAut Z.Vb) ((compactAct).toHomUnits g)).asIso

theorem regularCompactDeck_chart (g : G) :
    Z.j ≫ (regularCompactDeck D C B Z g).hom = (regularOpenDeck D C B g).hom ≫ Z.j :=
  Z.j_comp_extend (D.u ≫ (f₀)) rfl _ (MorphismProperty.Over.w ((openAct) g).asHom)

theorem regularCompactDeck_over (g : G) :
    (regularCompactDeck D C B Z g).hom ≫ Z.fb = Z.fb :=
  Z.extend_comp_fb (D.u ≫ (f₀)) rfl _ (MorphismProperty.Over.w ((openAct) g).asHom)

theorem regularCompactDeck_cartesian (g : G) :
    IsPullback (regularOpenDeck D C B g).hom Z.j Z.j (regularCompactDeck D C B Z g).hom :=
  Z.isPullback_extend (D.u ≫ (f₀)) rfl (regularOpenDeck D C B g) (MorphismProperty.Over.w ((openAct) g).asHom)

theorem regularCompactDeck_preserves (g : G) (x : Z.Vb) :
    x ∈ Set.range Z.j ↔ (regularCompactDeck D C B Z g).hom x ∈ Set.range Z.j :=
  (SetLike.ext_iff.mp (preimage_opensRange_of_isPullback (regularCompactDeck_cartesian D C B Z g).flip) x).symm

theorem regularCompactAction_injective : Function.Injective (compactAct) := by
  intro g h eq
  have coh : (regularCompactDeck D C B Z g).hom = (regularCompactDeck D C B Z h).hom :=
    congrArg CategoryTheory.End.asHom eq
  have opn : (regularOpenDeck D C B g).hom = (regularOpenDeck D C B h).hom := by
    apply (cancel_mono Z.j).mp
    rw [←regularCompactDeck_chart,←regularCompactDeck_chart,coh]
  apply regularOpenAction_injective D C B
  apply CategoryTheory.End.ext
  exact (forgetCover).map_injective opn

/-- Exact deck order on the complete covering curve. -/
theorem regularCompactDeck_order (g : G) :
    orderOf (CategoryTheory.End.of (regularCompactDeck D C B Z g).hom) = orderOf g :=
  orderOf_injective (compactAct) (regularCompactAction_injective D C B Z) g

variable {S : Type} [Field S] [Finite S] [CharP S 2]
local instance regularDeckBinaryAlgebra : Algebra (ZMod 2) S := (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local instance regularDeckFinitePunctures : Finite {x : Z.Vb // x ∉ Set.range Z.j} := Z.finite_compl.to_subtype
local notation "operator" g:arg => compactBinaryDeckEnd Z.j (regularCompactDeck D C B Z g) (regularCompactDeck_preserves D C B Z g)

/-- On the compact first cohomology of the original regular covering curve,
primitive characters of any fixed order have equal multiplicity for every
nontrivial odd-order deck element, including divisors of composite periods. -/
theorem regularCompactCyclotomicRanks [NeZero (2 : K₀)] (g : G)
    (nontrivial : 1 < orderOf g) (odd : Odd (orderOf g)) {n : ℕ} (npos : 0 < n) (dvd : n ∣ orderOf g)
    {x y : S} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    Module.finrank S (Module.End.eigenspace ((operator g).baseChange S) x) =
      Module.finrank S (Module.End.eigenspace ((operator g).baseChange S) y) := by
  have period : (CategoryTheory.End.of (regularCompactDeck D C B Z g).hom)^(orderOf g) = 1 := by
    rw [← regularCompactDeck_order D C B Z g]
    exact pow_orderOf_eq_one _
  have overField := Z.extend_comp_q (D.u ≫ (f₀)) rfl _ (MorphismProperty.Over.w ((openAct) g).asHom)
  exact compactFirstCyclotomicRanks Z.j Z.q _ _ (IsCurve.topologicalKrullDim_eq_one (f:=Z.q)).le
    overField nontrivial odd period npos dvd hx hy

/-- An odd cyclic subgroup has a generator acting with its exact order on the
proper model. Its primitive weights of each order have equal compact first rank. -/
theorem regularCyclicSubgroupRanks [NeZero (2 : K₀)] (H : Subgroup (G)) [IsCyclic H]
    (nontrivial : 1 < Nat.card H) (odd : Odd (Nat.card H)) :
    ∃ t : H, (∀ a : H, a ∈ Subgroup.zpowers t) ∧
      orderOf (CategoryTheory.End.of (regularCompactDeck D C B Z (t : G)).hom) = Nat.card H ∧
      ∀ {n : ℕ}, 0 < n → n ∣ Nat.card H → ∀ {x y : S}, IsPrimitiveRoot x n → IsPrimitiveRoot y n →
        Module.finrank S (Module.End.eigenspace ((operator (t : G)).baseChange S) x) =
          Module.finrank S (Module.End.eigenspace ((operator (t : G)).baseChange S) y) := by
  obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := H)
  have ord : orderOf (t : G) = Nat.card H := (orderOf_injective H.subtype Subtype.coe_injective t).trans
    (orderOf_eq_card_of_forall_mem_zpowers ht)
  refine ⟨t,ht,(regularCompactDeck_order D C B Z _).trans ord,?_⟩
  intro n hn dvd x y hx hy
  exact regularCompactCyclotomicRanks D C B Z (t : G) (ord ▸ nontrivial) (ord ▸ odd) hn (ord ▸ dvd) hx hy

end SubgroupPermutationCover
end DimensionGrowth.Fourier
