/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveScalarDeck
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterCover
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantDeckCoefficients
import all DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterCover

/-! Weight spaces in the actual finite direct image on a curve, under an
automorphism extending to a finite compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def linearEigenEquiv {S V W : Type*} [Field S] [AddCommGroup V] [Module S V]
    [AddCommGroup W] [Module S W] (e : V ≃ₗ[S] W) (F : Module.End S V) (G : Module.End S W)
    (nat : ∀ x, e (F x) = G (e x)) (t : S) : F.eigenspace t ≃ₗ[S] G.eigenspace t :=
  e.ofSubmodules _ _ (by
    ext w
    rw [Submodule.mem_map_equiv,Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff,
      ←e.injective.eq_iff,nat,e.map_smul,e.apply_symm_apply])
variable {U X Y : Scheme.{0}} (V : U.Etale)
  (j : U ⟶ X) [IsOpenImmersion j] (i : V.left ⟶ Y) [IsOpenImmersion i]
  (q : Y ⟶ X) [IsFinite q] (sq : IsPullback V.hom i j q) (a : V.left ≅ V.left) (b : Y ≅ Y)
  (hi : a.hom ≫ i = i ≫ b.hom) (ha : a.hom ≫ V.hom = V.hom) (hb : b.hom ≫ q = q)
  (S : Type) [Field S] [Finite S] [CharP S 2] [Algebra (ZMod 2) S]
  (pres : ∀ y : Y, y ∈ Set.range i ↔ b.hom y ∈ Set.range i)
local notation "L" => (constantSheaf V.left.smallEtaleTopology (ModuleCat.{0} S)).obj (ModuleCat.of S S)
local notation "A" => ((fourierCompactModuleFunctor j S 1).map (schemeConstantDeck V S a ha)).hom
local notation "B" => (compactBinaryDeckEnd i b pres).baseChange S
local notation "u₀" => inv (isoRestrictionConstant a (ModuleCat.{0} S) (ModuleCat.of S S))

include sq hi hb in
/-- Equivariant compact Shapiro and scalar extension identify the weight
space of every scalar in the genuine finite direct image on the base. -/
def geometricDirectImageEigenEquiv (z : S) :
    Module.End.eigenspace (A) z ≃ₗ[S] Module.End.eigenspace (B) z := by
  let c := curveScalarEquiv i 1 (Module.finBasis (ZMod 2) S)
  let sh := compactFiniteShapiro sq S 1 (L)
  let e := sh.trans c.symm
  have geom (x) : sh ((A) x) = compactDeckAction i a b hi (u₀) 1 (sh x) :=
    compactFiniteShapiro_deck sq S 1 a b hi ha hb (L) (u₀) x
  have natural (x) : e ((A) x) = (B) (e x) := by
    apply c.injective
    change c (c.symm (sh ((A) x))) = c ((B) (c.symm (sh x)))
    rw [c.apply_symm_apply,binaryCurveScalarEquiv_deck i a b hi S pres,c.apply_symm_apply]
    exact geom x
  exact linearEigenEquiv e (A) (B) natural z
end DimensionGrowth.Fourier
