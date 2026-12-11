/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyField
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSourceAction
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
import TauCeti.CategoryTheory.Sites.Point.Over
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointStalkMap
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-! Comparison of the monodromy action of a locally constant module with
precomposition on its small étale stalk, using the same pointed Galois cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open Stacks.ConstantSheaf EtaleCompactSections EllipticArtinSchreier DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 700000

variable {X : Scheme.{0}} (R : Type) [CommRing R]
local notation "M" => ModuleCat.{1} R
local notation "J" => X.smallEtaleTopology
local instance monodromySliceSheafify (V : X.Etale) : HasWeakSheafify ((J).over V) (M) := by
  let := hasSheafify_over_moduleCat.{1,0,0,1} (J) R V
  infer_instance

/-- On an irreducible trivializing neighbourhood, evaluation of a section at
a chosen geometric lift identifies its module of sections with the stalk. -/
theorem bijective_germ_of_trivialization (Φ : GrothendieckTopology.Point.{0} (J)) (F : Sheaf (J) (M))
    (V : X.Etale) [IrreducibleSpace V.left] (y : Φ.fiber.obj V) (N : M)
    (e : (constantSheaf ((J).over V) (M)).obj N ≅ ((J).overPullback _ V).obj F) :
    Function.Bijective (Φ.toPresheafFiber V y F.obj) := by
  let T : Over V := Over.mk (𝟙 V)
  let z : (Φ.over y).fiber.obj T := ⟨y, by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]; change Φ.fiber.map (𝟙 V) y = y; simp⟩
  let S := (constantSheaf ((J).over V) (M)).obj N
  let t := (toSheafify ((J).over V) ((Functor.const (Over V)ᵒᵖ).obj N)).app (op T)
  have : IrreducibleSpace T.left.left := inferInstanceAs (IrreducibleSpace V.left)
  have : IsIso t := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toSheafify_over_const_app R N T)
  let c := (Φ.over y).sheafFiberConstantSheafIso N
  have h : t ≫ (Φ.over y).toPresheafFiber T z S.obj ≫ c.hom = 𝟙 N :=
    (Φ.over y).toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom N T z
  have : IsIso (t ≫ (Φ.over y).toPresheafFiber T z S.obj ≫ c.hom) := h ▸ inferInstanceAs (IsIso (𝟙 N))
  have := IsIso.of_isIso_comp_left t ((Φ.over y).toPresheafFiber T z S.obj ≫ c.hom)
  have := IsIso.of_isIso_comp_right ((Φ.over y).toPresheafFiber T z S.obj) c.hom
  let H := ((J).overPullback _ V).obj F
  have nat := (Φ.over y).toPresheafFiber_naturality e.hom.hom T z
  have : IsIso (e.hom.hom.app (op T) ≫ (Φ.over y).toPresheafFiber T z H.obj) := nat ▸
    inferInstanceAs (IsIso ((Φ.over y).toPresheafFiber T z S.obj ≫ (Φ.over y).presheafFiber.map e.hom.hom))
  have := IsIso.of_isIso_comp_left (e.hom.hom.app (op T)) ((Φ.over y).toPresheafFiber T z H.obj)
  apply (ConcreteCategory.isIso_iff_bijective _).1
  change IsIso (Φ.toPresheafFiber T.left z.val F.obj)
  rw [← Φ.toPresheafFiber_presheafFiberOverIso_hom y F.obj T z]
  exact inferInstanceAs (IsIso ((Φ.over y).toPresheafFiber T z H.obj ≫ (Φ.presheafFiberOverIso y F.obj).hom))

/-- A source automorphism acting trivially on the small module stalk also
acts trivially on the monodromy module of the same locally constant sheaf. -/
theorem monodromy_eq_one_of_sourceStalk [IrreducibleSpace X] (unibranch : IsGeometricallyUnibranch X)
    (x : GeometricPoint X) (sheaf : Sheaf X.smallEtaleTopology (ModuleCat.{1} R)) (lc : ftlcProperty X R sheaf)
    (α : x.source ≅ x.source) (fixPoint : α.hom ≫ x.hom = x.hom)
    (fixed : ((smallEtalePointHom X (⟨α.hom,fixPoint⟩ : GeometricPoint.Hom x x)).sheafFiber (A := M)).app sheaf =
      𝟙 (((Scheme.pointSmallEtale x.hom).sheafFiber (A := M)).obj sheaf)) :
    ((monodromyAction (C := M) x).obj sheaf.obj).ρ (x.sourceAutElement α fixPoint) = 1 := by
  obtain ⟨A,N,_,⟨e⟩⟩ := trivializedByPointedGaloisCovers unibranch x R sheaf lc
  let V := (PointedGaloisCover.toEtale x).obj A
  let Φ := Scheme.pointSmallEtale x.hom
  let y : Φ.fiber.obj V := Over.homMk A.basePt.val A.basePt.property
  let u := smallEtalePointHom X (⟨α.hom,fixPoint⟩ : GeometricPoint.Hom x x)
  let σ := x.sourceAutElement α fixPoint
  let f := (finiteEtaleToEtale X).map (galoisAutHom x σ A)
  have lift : Φ.fiber.map f y = u.hom.app V y := by
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val (galoisAutHom_pt x σ A)
  have eq : sheaf.obj.map f.op ≫ Φ.toPresheafFiber V y sheaf.obj = Φ.toPresheafFiber V y sheaf.obj := by
    rw [Φ.toPresheafFiber_w, lift, ← AffineEtaleStalk.pointMap_germ]
    change _ ≫ u.sheafFiber.app sheaf = _
    rw [fixed, Category.comp_id]
  have : IrreducibleSpace V.left := A.irreducibleSpace unibranch
  have germ := (bijective_germ_of_trivialization R Φ sheaf V y N e).injective
  apply CategoryTheory.End.ext
  apply ModuleCat.hom_ext
  ext v
  obtain ⟨w,rfl⟩ := (e.monodromyEquiv unibranch).surjective v
  exact (monodromyAction_ρ_ι_apply sheaf.obj σ (op A) w).trans
    (congrArg (e.monodromyEquiv unibranch) (germ (ConcreteCategory.congr_hom eq w)))

end DimensionGrowth.Katz
