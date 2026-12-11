/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterLine
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalk

/-! The Artin–Schreier torsor on the small étale site. We form the sheaf
associated to the represented presheaf and compute its geometric stalk
using sheafification invariance and Yoneda. -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace DimensionGrowth.ArtinSchreierTwist

variable (k : Type) [Field k] [Fintype k] {A : Type} [CommRing A]
  (r : A) (et : Algebra.Etale A (Cover k r))

/-- The affine Artin–Schreier cover as an object of the actual small
étale site of the affine base. -/
def siteObject : (Spec (.of A)).Etale :=
  AffineEtaleStalk.siteObject A (Cover k r) et

/-- Sheaf associated to the represented presheaf on the small étale site. -/
def torsorSheaf : Sheaf (Scheme.smallEtaleTopology (Spec (.of A))) (Type) :=
  AffineEtaleStalk.sheaf A (Cover k r) et

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (f : A →+* Ω)

/-- A geometric point of the represented étale object is precisely an
algebra homomorphism over its specified affine base point. -/
def geometricPointsEquiv :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.obj (siteObject k r et) ≃
      PointsOver k r f :=
  AffineEtaleStalk.geometricPointsEquiv A (Cover k r) et f

/-- The genuine small-étale geometric stalk of the torsor sheaf is the
set of all roots of the original polynomial in the chosen field. -/
def stalkRoots :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).sheafFiber.obj (torsorSheaf k r et) ≃
      Fibre k (f r) :=
  (AffineEtaleStalk.stalkOver A (Cover k r) et f).trans (pointsEquiv k r f)

variable [Algebra k A]

/-- The coordinate-ring map for translation by a constant in the base field. -/
def deck (a : k) : PointsOver k r (AdjoinRoot.of (equation k r)) :=
  (pointsEquiv k r _).symm ⟨generator k r + algebraMap k (Cover k r) a, by
    change FiniteField.frobeniusAlgHom k (Cover k r) _ - _ = _
    rw [map_add, AlgHom.commutes]
    change generator k r ^ Fintype.card k + _ - (generator k r + _) = _
    linear_combination generator_equation k r⟩

theorem deck_generator (a : k) :
    (deck k r a).val (generator k r) = generator k r + algebraMap k (Cover k r) a :=
  congrArg Subtype.val ((pointsEquiv k r _).apply_symm_apply _)

/-- Translation as an endomorphism of the representing small-étale object. -/
def siteDeck (a : k) : siteObject k r et ⟶ siteObject k r et :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (deck k r a).val)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of (equation k r))) = _
    rw [← Spec.map_comp]
    exact congrArg (fun j : A →+* Cover k r ↦ Spec.map (CommRingCat.ofHom j)) (deck k r a).property)

/-- On the actual site fibre the global deck map adds the specified field
constant to the root coordinate. -/
theorem geometricPointsEquiv_deck [Algebra k Ω] (compatible : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a)
    (a : k) (x : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.obj (siteObject k r et)) :
    pointsEquiv k r f (geometricPointsEquiv k r et f
      ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).fiber.map (siteDeck k r et a) x)) =
      shift (pointsEquiv k r f (geometricPointsEquiv k r et f x)) a := by
  apply Subtype.ext
  let g := geometricPointsEquiv k r et f x
  let l : Spec (.of Ω) ⟶ Spec (.of (Cover k r)) := x.left
  change (Spec.preimage (l ≫ Spec.map (CommRingCat.ofHom (deck k r a).val))).hom (generator k r) =
    g.val (generator k r) + algebraMap k Ω a
  rw [Spec.preimage_comp, Spec.preimage_map]
  change g.val ((deck k r a).val (generator k r)) = _
  rw [deck_generator, map_add]
  apply congrArg (g.val (generator k r) + ·)
  change g.val ((AdjoinRoot.of (equation k r)) (algebraMap k A a)) = _
  exact (DFunLike.congr_fun g.property (algebraMap k A a)).trans (compatible a)

end DimensionGrowth.ArtinSchreierTwist
