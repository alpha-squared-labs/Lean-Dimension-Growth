/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioGeometricPhaseComparison
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineSchemeGroup
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineArtinSchreierCharacter
import all DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSchemeMonodromy

/-! On every affine of the original punctured parameter, the Artin–Schreier
factor in the ratio representation is the small étale geometric phase character. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry CommAlgCat
namespace DimensionGrowth
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [Algebra k Ω] [IsScalarTower k A Ω]
  [ConnectedSpace (Spec (.of A))]
local notation "x" => ratioAffineSchemePoint A Ω
local notation "F" => finiteEtaleFiberFunctor (x)
local notation "T" => FiniteEtale.fiber.{0} A Ω
variable (r : A)
local notation "Y" => Opposite.op (affinePhaseAlgebra k r)
local notation "I" => ratioAffineSchemeFiberIso A Ω
local notation "e" => ratioAffineSchemeGroup A Ω

def ratioSchemePhaseLift (o : Cover k r →ₐ[A] Ω) :
    (F).obj (Stacks.ArtinSchreier.cover k A r) := (I).hom.app (Y) o

theorem ratioSchemePhase_translation (o : Cover k r →ₐ[A] Ω) (g : EtaleFundamentalGroup _ (x)) :
    (Stacks.ArtinSchreier.torsorCover k A r).character (x) (ratioSchemePhaseLift Ω r o) g =
      affinePhaseTranslation k Ω r o ((e) g) := by
  let a := (affinePhaseTranslation k Ω r o ((e) g)).toAdd
  let p := ratioSchemePhaseLift Ω r o
  have moved : ((e) g).asIso.hom.app (Y) o = (T).map (affinePhaseDeck k r a).op o := by
    apply affinePhaseRoot_injective k Ω r
    rw [affinePhaseRoot_shift]
    exact Subtype.ext (coordinate_spec _ _)
  have comm := NatTrans.naturality_apply (I).hom (affinePhaseDeck k r a).op (show ((T) ⋙ FintypeCat.incl).obj (Y) from o)
  have acted := ratioAffineSchemeFiberIso_action A Ω g (Y) o
  apply Multiplicative.toAdd.injective
  apply (Stacks.ArtinSchreier.torsorCover k A r).character_eq_of_smul (x) p g p
  change g.asIso.hom.app ((finiteEtaleSpecPoint A).obj (Y)) ((I).hom.app (Y) o)=_
  rw [←acted,moved]
  refine comm.trans ?_
  apply Subtype.ext
  change _ ≫ Spec.map (CommRingCat.ofHom (deck k r a).val) =
    _ ≫ Spec.map (CommRingCat.ofHom (Stacks.ArtinSchreier.translate k r a).toRingHom)
  rw [SchemeMonodromy.deck_eq]
  rfl

theorem ratioSchemePhase_character {C : Type} [CommRing C] (ψ : AddChar k C) (o : Cover k r →ₐ[A] Ω) :
    (affinePhaseCharacter k Ω r o ψ).comp (e).toMonoidHom =
      Stacks.ArtinSchreier.artinSchreierCharacter k A r ψ (x) (ratioSchemePhaseLift Ω r o) := by
  apply MonoidHom.ext
  intro g
  change ((ψ.toMonoidHom.toHomUnits (affinePhaseTranslation k Ω r o ((e) g)))⁻¹ : Cˣ) =
    ψ.toMonoidHom.toHomUnits (((Stacks.ArtinSchreier.torsorCover k A r).character (x) (ratioSchemePhaseLift Ω r o) g)⁻¹)
  rw [map_inv,ratioSchemePhase_translation]

end DimensionGrowth
