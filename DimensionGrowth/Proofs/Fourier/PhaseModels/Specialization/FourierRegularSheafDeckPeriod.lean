/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverPermutationSheaf
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckCompactRanks
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverPermutationSheaf
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckCompactRanks
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck

/-! The action of the original finite quotient on the regular covering
sheaf, with the inverse required for scheme pullback. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "G" => Gal(C.N/RatFunc (Alg k))
local notation "V" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
namespace SubgroupPermutationCover
variable (S : Type) [CommRing S]
local notation "M" => ModuleCat.{0} S
local notation "const" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "direct" => (etaleModuleDirectImage B.cover.hom S).obj (const)
local notation "F" => (finiteEtaleToEtale (U)) ⋙ ArtinSchreierTwist.freeSections S (U) ⋙
  presheafToSheaf (U).smallEtaleTopology (M)
local notation "D₀" g:arg h:arg => schemeConstantDeck (V) S (regularOpenDeck D C B g) h

/-- The permutation action transferred to the actual finite direct image. -/
def regularSheafDeckAction : (G) →* CategoryTheory.End (direct) :=
  (regularPermutationGeometricIso D C B S).conj.toMonoidHom.comp
    (((F).mapEnd (X:=B.cover)).comp (regularOpenAction D C B))

/-- Scheme pullback by g corresponds to the inverse group element on
the free permutation presentation. -/
theorem regularSheafDeckAction_inv (g : G) (homOver : (regularOpenDeck D C B g).hom ≫ B.cover.hom = B.cover.hom) :
    regularSheafDeckAction D C B S g⁻¹ = .of (D₀ g homOver) := by
  let I := regularPermutationGeometricIso D C B S
  apply CategoryTheory.End.ext
  change I.inv ≫ (F).map ((regularOpenAction D C B g⁻¹).asHom) ≫ I.hom = D₀ g homOver
  have comp : (F).map ((regularOpenAction D C B g⁻¹).asHom) ≫ I.hom = I.hom ≫ D₀ g homOver :=
    regularPermutationGeometricIso_deck D C B S g
  rw [comp,Iso.inv_hom_id_assoc]

/-- The genuine sheaf deck pullback is killed by the order of the
original group element, over every commutative coefficient ring. -/
theorem regularSheafDeck_period (g : G) (homOver : (regularOpenDeck D C B g).hom ≫ B.cover.hom = B.cover.hom) :
    (CategoryTheory.End.of (D₀ g homOver))^(orderOf g) = 1 := by
  rw [←regularSheafDeckAction_inv D C B S g homOver]
  let ρ := regularSheafDeckAction D C B S
  exact (ρ.map_pow g⁻¹ (orderOf g)).symm.trans (by rw [inv_pow,pow_orderOf_eq_one,inv_one,map_one])

end SubgroupPermutationCover
end DimensionGrowth.Fourier
