/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverPermutationSheaf
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoinducedWeights
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFrobeniusTrace
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkAction
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverPermutationSheaf
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkAction

/-! Both the generic and deck actions on the original permutation stalk, in
coordinates on the geometric sheets of the regular covering curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U : Scheme.{0}} (S : Type) [Field S] (Φ : U.smallEtaleTopology.Point)
local notation "M" => ModuleCat.{0} S
local notation "F" => ArtinSchreierTwist.freeSections S U ⋙ presheafToSheaf U.smallEtaleTopology (M)
private theorem freeStalk_map {V W : U.Etale} (f : V ⟶ W) :
    Φ.sheafFiber.map ((F).map f) ≫ (EtaleFiniteTrace.freeStalk S W Φ).hom =
      (EtaleFiniteTrace.freeStalk S V Φ).hom ≫ (ModuleCat.free S).map (Φ.fiber.map f) := by
  let c := Functor.associator (ArtinSchreierTwist.freeSections S U) (presheafToSheaf U.smallEtaleTopology (M)) Φ.sheafFiber ≪≫
    Functor.isoWhiskerLeft _ (Φ.presheafToSheafCompSheafFiberIso (M)) ≪≫ ArtinSchreierTwist.freeFibre S U Φ
  exact c.hom.naturality f

@[expose] def finiteCoverSheetCoordinates (Y : FiniteEtaleOver U) (x : GeometricPoint U) :
    (Scheme.pointSmallEtale x.hom).fiber.obj ((finiteEtaleToEtale U).obj Y) ≃ (finiteEtaleFiberFunctor x).obj Y where
  toFun t := ⟨t.left,Over.w t⟩
  invFun t := Over.homMk t.val t.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "U₀" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "V₀" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U₀).Etale)
local notation "η" => curveGeometricGenericPoint (Alg k) D.u
local notation "pt" => Scheme.pointSmallEtale (η).hom
local notation "sh" => (finiteEtaleFiberFunctor (η)).obj B.cover
local notation "p" => (pt).fiber.obj (V₀)
local notation "G" => Gal(C.N/RatFunc (Alg k))
local notation "free₀" => ArtinSchreierTwist.freeSections S (U₀) ⋙ presheafToSheaf (U₀).smallEtaleTopology (M)
local notation "perm" => coverPermutationSheaf S (V₀)
local notation "e" => finiteCoverSheetCoordinates B.cover (η)
local instance regularPointSheetFinite : Finite (p) := Finite.of_equiv (sh) (e).symm
local notation "oa" => SubgroupPermutationCover.regularOpenAction D C B
local notation "aut" g:arg => (Aut.unitsEndEquivAut B.cover) ((oa).toHomUnits g)
local notation "d" g:arg => (finiteEtaleToEtale (U₀)).mapIso (aut g).asIso
local notation "δ" g:arg => (finiteEtaleFiberFunctor (η)).map ((oa) g).asHom

namespace SubgroupPermutationCover
/-- Values on the actual sheets of the regular cover are coordinates of the
small stalk of its free permutation sheaf. -/
@[expose] def regularPermutationStalk :
    ((pt).sheafFiber (A := M)).obj (perm) ≃ₗ[S] ((sh) → S) :=
  (EtaleFiniteTrace.freeStalk S (V₀) (pt)).toLinearEquiv.trans
    ((Finsupp.linearEquivFunOnFinite S S (p)).trans (LinearEquiv.piCongrLeft' S (fun _ ↦ S) (e)))

theorem regularPermutationStalk_deck (g : G) (v) (t : sh) :
    regularPermutationStalk S D C B ((pt).sheafFiber.map ((free₀).map (d g).inv) v) t =
      regularPermutationStalk S D C B v ((δ g) t) := by
  let f : ((pt).sheafFiber (A := M)).obj (perm) →ₗ[S] ((p) →₀ S) :=
    (EtaleFiniteTrace.freeStalk S (V₀) (pt)).hom.hom
  have nat := ConcreteCategory.congr_hom (freeStalk_map S (pt) (d g).inv) v
  change f ((pt).sheafFiber.map ((free₀).map (d g).inv) v) ((e).symm t) =
    f v ((e).symm ((δ g) t))
  change f ((pt).sheafFiber.map ((free₀).map (d g).inv) v) =
    (ModuleCat.free S).map ((pt).fiber.map (d g).inv) (f v) at nat
  rw [nat]
  let u := ((pt).fiber.mapIso (d g)).toEquiv
  change Finsupp.mapDomain u.symm (f v) ((e).symm t) = f v (u ((e).symm t))
  have hr := Finsupp.mapDomain_apply_of_injective u.symm.injective (f v) (u ((e).symm t))
  rwa [u.symm_apply_apply] at hr

local notation "Ω" => AlgebraicClosure (RatFunc (Alg k))
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op
local notation "act" τ:arg => smallEtalePointHom (U₀)
  (⟨(src τ).hom,sourceAut_fixesCurveGenericPoint (Alg k) D.u τ⟩ : GeometricPoint.Hom (η) (η))
local notation "π" => curveGenericMonodromy (Alg k) D.u
theorem regularPermutationStalk_monodromy (τ : Gal((Ω)/(RatFunc (Alg k)))) (v) (t : sh) :
    regularPermutationStalk S D C B ((act τ).sheafFiber.app (perm) v)
      ((π) (τ.restrictNormal (GenericPoint (Alg k))) • t) = regularPermutationStalk S D C B v t := by
  let f : ((pt).sheafFiber (A := M)).obj (perm) →ₗ[S] ((p) →₀ S) :=
    (EtaleFiniteTrace.freeStalk S (V₀) (pt)).hom.hom
  have nat := ConcreteCategory.congr_hom (EtaleFiniteTrace.freeStalk_action S (V₀) (pt) (act τ)) v
  change f ((act τ).sheafFiber.app (perm) v) = (ModuleCat.free S).map ((act τ).hom.app (V₀)) (f v) at nat
  change f ((act τ).sheafFiber.app (perm) v) ((e).symm _) = f v ((e).symm t)
  rw [nat]
  let γ := (π) (τ.restrictNormal (GenericPoint (Alg k)))
  have eq (x : sh) : (e).symm (γ • x) = (act τ).hom.app (V₀) ((e).symm x) := by
    apply Over.OverMorphism.ext
    change (γ • x).val = (src τ).hom ≫ x.val
    rw [show γ = _ from curveGenericMonodromy_sourceAction (Alg k) D.u τ]
    exact (η).sourceAutElement_app_coe _ _ _ _
  have inj : Function.Injective ((act τ).hom.app (V₀)) := by
    intro a b h
    obtain ⟨a,rfl⟩ := (e).symm.surjective a
    obtain ⟨b,rfl⟩ := (e).symm.surjective b
    rw [←eq,←eq] at h
    exact congrArg (e).symm (MulAction.injective γ ((e).symm.injective h))
  rw [eq t]
  exact Finsupp.mapDomain_apply_of_injective inj (f v) ((e).symm t)

local notation "L" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "Y" => (etaleModuleDirectImage B.cover.hom S).obj (L)
local notation "cmp" => regularPermutationGeometricIso D C B S
local notation "deck" g:arg => schemeConstantDeck (V₀) S (coverDeckSchemeIso (V₀) (d g)) (MorphismProperty.Over.w (d g).hom)

/-- The small geometric stalk of the genuine finite direct image on the punctured line. -/
@[expose] def regularDirectStalk :
    ((pt).sheafFiber (A := M)).obj (Y) ≃ₗ[S] ((sh) → S) :=
  ((pt).sheafFiber.mapIso (cmp).symm).toLinearEquiv.trans (regularPermutationStalk S D C B)

theorem regularDirectStalk_deck (g : G) (v) (t : sh) :
    regularDirectStalk S D C B ((pt).sheafFiber.map (deck g) v) t =
      regularDirectStalk S D C B v ((δ g) t) := by
  let f := (free₀).map (d g).inv
  have square : (deck g) ≫ (cmp).inv = (cmp).inv ≫ f := by
    apply (cancel_mono (cmp).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,
      regularPermutationGeometricIso_deck,Iso.inv_hom_id_assoc]
  have n₀ := congrArg (fun h ↦ (pt).sheafFiber.map h) square
  simp only [Functor.map_comp] at n₀
  have nat := ConcreteCategory.congr_hom n₀ v
  change (pt).sheafFiber.map (cmp).inv ((pt).sheafFiber.map (deck g) v) =
    (pt).sheafFiber.map f ((pt).sheafFiber.map (cmp).inv v) at nat
  change regularPermutationStalk S D C B ((pt).sheafFiber.map (cmp).inv _) t = _
  rw [nat]
  exact regularPermutationStalk_deck S D C B g _ t

theorem regularDirectStalk_monodromy (τ : Gal((Ω)/(RatFunc (Alg k)))) (v) (t : sh) :
    regularDirectStalk S D C B ((act τ).sheafFiber.app (Y) v)
      ((π) (τ.restrictNormal (GenericPoint (Alg k))) • t) = regularDirectStalk S D C B v t := by
  have nat := ConcreteCategory.congr_hom ((act τ).sheafFiber.naturality (cmp).inv) v
  change (act τ).sheafFiber.app (perm) ((pt).sheafFiber.map (cmp).inv v) =
    (pt).sheafFiber.map (cmp).inv ((act τ).sheafFiber.app (Y) v) at nat
  change regularPermutationStalk S D C B ((pt).sheafFiber.map (cmp).inv _) _ = _
  rw [←nat]
  exact regularPermutationStalk_monodromy S D C B τ _ t

end SubgroupPermutationCover
end DimensionGrowth.Fourier
