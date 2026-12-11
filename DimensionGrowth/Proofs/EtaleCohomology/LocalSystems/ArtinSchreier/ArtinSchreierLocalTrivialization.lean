/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCoverGenerator
public import TauCeti.CategoryTheory.Sites.Point.Over
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf
public import TauCeti.CategoryTheory.MorphismProperty.Over
public import Mathlib.CategoryTheory.Sites.Equivalence

/-! The character sheaf is constant of rank one after restriction to the
Artin–Schreier cover. The trivialization is induced by its tautological
weighted section, hence it works in every coefficient characteristic. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.ArtinSchreierTwist

-- The slice has the ordinary small étale topology of the covering scheme:
-- in either presentation a family covers exactly when its images cover.
local instance : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Etale.{0}) :=
  (inferInstance : MorphismProperty.IsMultiplicative (@AlgebraicGeometry.Etale.{0})).toIsStableUnderComposition

abbrev sliceEquiv {B : Scheme.{0}} (U : B.Etale) : Over U ≌ U.left.Etale :=
  MorphismProperty.Over.iteratedSliceEquiv U

local instance sliceDense {B : Scheme.{0}} (U : B.Etale) :
    (sliceEquiv U).inverse.IsDenseSubsite
      U.left.smallEtaleTopology (B.smallEtaleTopology.over U) where
  functorPushforward_mem_iff {W R} := by
    obtain ⟨ι,Z,f,rfl⟩ := R.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
      Scheme.ofArrows_mem_smallEtaleTopology_iff, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    rfl

local instance sliceSheafify {B : Scheme.{0}} (U : B.Etale) (D : Type*) [Category.{0} D]
    [HasSheafify U.left.smallEtaleTopology D] [HasFiniteLimits D] : HasSheafify (B.smallEtaleTopology.over U) D :=
  (sliceEquiv U).hasSheafify (B.smallEtaleTopology.over U) U.left.smallEtaleTopology D

variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [CommRing Λ]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)

local notation "X" => siteObject k r et
local notation "F" => characterSheaf r et ψ
local notation "M" => ModuleCat.of Λ Λ
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of A))

/-- On each object over the torsor, multiply the restriction of the
canonical section by the indicated coefficient. -/
def coverSectionMap : (Functor.const (Over X)ᵒᵖ).obj M ⟶ ((F).over X).obj where
  app U := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ ((F).obj.map U.unop.hom.op (coverGenerator r et ψ)))
  naturality {U V} j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Λ at a
    change a • (F).obj.map V.unop.hom.op _ = (F).obj.map j.unop.left.op (a • (F).obj.map U.unop.hom.op _)
    erw [map_smul, ← Functor.map_comp_apply, ← op_comp, Over.w]

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] (f : A →+* Ω)
  (base : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a) (x : geometricLifts r et f)

set_option maxHeartbeats 600000 in
include base in
/-- On every induced point of the slice, the section map is an isomorphism. -/
theorem coverSectionMap_stalk : IsIso (((sitePointOf f).over x).presheafFiber.map (coverSectionMap r et ψ)) := by
  let Φ := sitePointOf f
  let Ψ := Φ.over x
  let α := coverSectionMap r et ψ
  let o : Ψ.presheafFiber.obj ((F).over X).obj ≅ Φ.presheafFiber.obj (F).obj := Φ.presheafFiberOverIso x (F).obj
  let c := Ψ.presheafFiberConstIso M
  let e : Φ.presheafFiber.obj (F).obj ≅ M := (characterStalkEvaluation r et ψ f base (rootAtPoint r et f x)).toModuleIso
  let T := Over.mk (𝟙 X)
  let y : Ψ.fiber.obj T := ⟨x, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr (by simp [T])⟩
  have id : c.inv ≫ Ψ.presheafFiber.map α ≫ o.hom ≫ e.hom = 𝟙 M := by
    have germ : Ψ.toPresheafFiber T y ((F).over X).obj ≫ o.hom ≫ e.hom =
        Φ.toPresheafFiber X x (F).obj ≫ e.hom := Φ.toPresheafFiber_presheafFiberOverIso_hom_assoc x (F).obj T y e.hom
    rw [show c.inv = _ from Ψ.presheafFiberConstIso_inv M T y, Ψ.toPresheafFiber_naturality_assoc, germ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Λ at a
    change characterStalkEvaluation r et ψ f base (rootAtPoint r et f x)
      (Φ.toPresheafFiber X x (F).obj (a • (F).obj.map (𝟙 X).op (coverGenerator r et ψ))) = a
    let z := coverGenerator r et ψ
    have v : (F).obj.map (𝟙 X).op z = z := congrArg (fun j : (F).obj.obj (op X) ⟶ _ ↦ j z) ((F).obj.map_id (op X))
    let b := Φ.toPresheafFiber X x (F).obj
    let ev := characterStalkEvaluation r et ψ f base (rootAtPoint r et f x)
    exact (congrArg (fun w ↦ ev (b (a • w))) v).trans ((congrArg ev (b.hom.map_smul a z)).trans
      ((ev.map_smul a (b z)).trans ((congrArg (a * ·) (coverGenerator_evaluate r et ψ f base x)).trans (mul_one a))))
  have comparison : Ψ.presheafFiber.map α = c.hom ≫ e.inv ≫ o.inv := by
    apply (cancel_epi c.inv).mp
    apply (cancel_mono (o.hom ≫ e.hom)).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using id
  change IsIso (Ψ.presheafFiber.map α)
  rw [comparison]
  infer_instance

private theorem coverSectionMap_at {L : Type} [Field L] [IsSepClosed L]
    (p : Spec (.of L) ⟶ Spec (.of A)) (x : (Scheme.pointSmallEtale p).fiber.obj X) :
    IsIso (((Scheme.pointSmallEtale p).over x).presheafFiber.map (coverSectionMap r et ψ)) := by
  obtain ⟨f,rfl⟩ : ∃ f : A →+* L, Spec.map (CommRingCat.ofHom f) = p := ⟨(Spec.preimage p).hom, Spec.map_preimage p⟩
  let : Algebra k L := (f.comp (algebraMap k A)).toAlgebra
  exact coverSectionMap_stalk r et ψ f (fun _ ↦ rfl) x

/-- Sheafification of the coefficient-to-section map on the cover is an
isomorphism, by the conservative family of lifted geometric points. -/
theorem coverSectionMap_localEquivalence : ((J).over X).W (coverSectionMap r et ψ) := by
  let h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' (Spec (.of A))).over X
  apply (h.W_iff _).mpr
  rintro ⟨_,⟨⟨⟨_,⟨s⟩⟩,x⟩⟩⟩
  exact coverSectionMap_at r et ψ _ x

/-- Over the chosen étale covering object, the original sheaf is
isomorphic to the constant rank-one module sheaf. -/
def coverTrivialization : (constantSheaf ((J).over X) (ModuleCat Λ)).obj M ≅ (F).over X :=
  letI := (GrothendieckTopology.W_iff _ _).mp (coverSectionMap_localEquivalence r et ψ)
  asIso ((presheafToSheaf _ _).map (coverSectionMap r et ψ)) ≪≫
    asIso ((sheafificationAdjunction _ _).counit.app ((F).over X))

/-- Every point of the base has a preimage under this trivializing étale
map: its affine algebra is finite free of strictly positive rank. -/
theorem cover_surjective [Nontrivial A] : Function.Surjective (siteObject k r et).hom := by
  obtain ⟨b⟩ := (finiteEtale_fibre k A r).2
  let : Nonempty (Fin (Fintype.card k)) := ⟨⟨0, Fintype.card_pos⟩⟩
  let : Nontrivial (Cover k r) := b.repr.toEquiv.nontrivial
  let : Module.Free A (Cover k r) := Module.Free.of_basis b
  let : Module.Finite A (Cover k r) := Module.Finite.of_basis b
  exact Algebra.IsIntegral.comap_surjective A (Cover k r)

open FixedSquareEllipticOpen EllipticArtinSchreier in
/-- The original complex character lifted to the chosen 2-adic coefficients
is trivialized on this one surjective étale cover of the pencil's smooth open. -/
theorem _root_.DimensionGrowth.FixedSquareEllipticOpen.additiveCharacterSheaf_trivialization
    [NeZero (2:k)] [NeZero (3:k)] (m d e : k) (ι : Coeff →+* ℂ) (χ : AddChar k ℂ) :
    let U := siteObject k (parameter m d e) (characterCover_etale m d e).1
    Function.Surjective U.hom ∧ Nonempty ((constantSheaf ((Scheme.smallEtaleTopology
      (Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e)))).over U) (ModuleCat Coeff)).obj (ModuleCat.of Coeff Coeff) ≅
        (additiveCharacterSheaf m d e ι χ).over U) := by
  let : IsDomain (FixedSquareEllipticOpen.Ring m d e) := Localization.Away.isDomain (by
    intro h
    have deg := fixedSquareDiscriminant_degree m d e
    simp [h] at deg)
  exact ⟨cover_surjective (parameter m d e) (characterCover_etale m d e).1,
    ⟨coverTrivialization (parameter m d e) (characterCover_etale m d e).1 (twoAdicLift ι χ)⟩⟩

end DimensionGrowth.ArtinSchreierTwist
