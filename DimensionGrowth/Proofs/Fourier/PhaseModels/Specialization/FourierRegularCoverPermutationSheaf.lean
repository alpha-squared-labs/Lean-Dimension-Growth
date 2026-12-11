/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverDeck
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveOddCharacterCover
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck

/-! A deck-equivariant free permutation presentation of the direct image
on the original regular cover. The same presentation intertwines all deck elements. -/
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
local notation "x₀" => curveGeometricGenericPoint (Alg k) D.u
local notation "V" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local instance regularSheetGaloisConnected : ConnectedSpace B.cover.left := B.connected
local instance regularPermOpenNonempty : Nonempty B.cover.left := @ConnectedSpace.toNonempty _ _ B.connected
local instance regularPermFinite : IsFinite (V).hom := B.cover.prop.1
namespace SubgroupPermutationCover
local notation "e" => regularSheets D C B
local notation "oa" => regularOpenAction D C B
local notation "aut" g:arg => (Aut.unitsEndEquivAut B.cover) ((oa).toHomUnits g)

theorem regularIsGalois : PreGaloisCategory.IsGalois B.cover := by
  have : PreGaloisCategory.IsConnected B.cover := isConnected_of_connectedSpace_left _
  apply (PreGaloisCategory.isGalois_iff_pretransitive (finiteEtaleFiberFintypeFunctor (U) (x₀)) _).mpr
  apply EtaleFundamentalGroup.isPretransitive_aut_of_forall_exists_map_eq (x₀)
  intro x y
  refine ⟨aut (((e) x)⁻¹ * (e) y)⁻¹,(e).injective ?_⟩
  change (e) ((finiteEtaleFiberFunctor (x₀)).map ((oa) (((e) x)⁻¹ * (e) y)⁻¹).asHom x) = (e) y
  rw [regularOpenAction_sheets,inv_inv,mul_inv_cancel_left]

local instance regularSheetGalois : PreGaloisCategory.IsGalois B.cover := regularIsGalois D C B
local instance regularSheetAutFinite : Finite (Aut B.cover) :=
  Finite.of_equiv ((finiteEtaleFiberFintypeFunctor (U) (x₀)).obj B.cover)
    (PreGaloisCategory.evaluationEquivOfIsGalois (finiteEtaleFiberFintypeFunctor (U) (x₀)) B.cover ((e).symm 1)).symm
variable (S : Type) [CommRing S]
local notation "M" => ModuleCat.{0} S
local notation "const" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "split" => fun σ : Aut B.cover ↦ (finiteEtaleToEtale (U)).map σ.asIso.hom
local notation "sur" => fun z ↦ surjective_of_finiteEtale B.cover z
local notation "direct" => (etaleModuleDirectImage B.cover.hom S).obj (const)
local notation "perm" => coverPermutationSheaf S (V)
local notation "F" => ArtinSchreierTwist.freeSections S (U) ⋙ presheafToSheaf (U).smallEtaleTopology (M)
local notation "d" g:arg => (finiteEtaleToEtale (U)).mapIso (aut g).asIso

/-- A simultaneous presentation of the finite direct image as the free linear sheaf
on the covering object; this one comparison is natural in every deck element. -/
def regularPermutationGeometricIso : (perm) ≅ (direct) :=
  permutationGeometricDirectImageIso (V) S (sur) (split) (galoisCover_deck_enumerates B.cover)

/-- In free-section coordinates the genuine pullback by a deck automorphism
is induced by the inverse automorphism on basis elements. -/
theorem regularPermutationGeometricIso_deck (g : G) :
    (F).map (d g).inv ≫ (regularPermutationGeometricIso D C B S).hom =
      (regularPermutationGeometricIso D C B S).hom ≫
        schemeConstantDeck (V) S (coverDeckSchemeIso (V) (d g)) (MorphismProperty.Over.w (d g).hom) :=
  permutationGeometricDirectImageIso_deck (V) S (sur) (split) (galoisCover_deck_enumerates B.cover) (d g).symm
end SubgroupPermutationCover
end DimensionGrowth.Fourier
