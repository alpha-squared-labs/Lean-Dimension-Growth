/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyGerms
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.CategoryTheory.Sites.Point.LocalizedPoint
public import StacksFrontier.CategoryTheory.Sites.Point.ConstantSheafFiber

/-! On a geometrically unibranch irreducible parameter chart, a finite-type
locally constant module sheaf is split on a pointed finite Galois cover.
Sections on such a cover identify its monodromy module with its actual stalk. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem iso_germ_transfer {C : Type*} [Category* C] {W W' T T' : C}
    (f : W ⟶ T) (g : W' ⟶ T') (s : W ⟶ W') (k : T ⟶ T')
    (eqn : f ≫ k = s ≫ g) [IsIso f] [IsIso k] [IsIso s] : IsIso g := by
  apply (isIso_comp_left_iff s g).mp
  rw [← eqn]
  infer_instance

variable {R : Type} [CommRing R] {X : Scheme.{0}} [IrreducibleSpace X]
    (hX : IsGeometricallyUnibranch X) {x y : GeometricPoint X}
    (t : finiteEtaleFiberFunctor y ≅ finiteEtaleFiberFunctor x)
local notation "D" => ModuleCat.{1} R
local notation "J" => X.smallEtaleTopology
local notation "Ψ" => Scheme.pointSmallEtale y.hom

local instance (W : X.Etale) : HasSheafify ((J).over W) (D) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (J) R W
attribute [local instance] ModuleCat.hasLimitsOfSize
include hX in
private theorem isIso_germ_splitCover {A : PointedGaloisCover x} {F : Sheaf (J) (D)}
    {M : (D)} (e : GaloisTrivialization A F M) :
    IsIso ((Ψ).toPresheafFiber ((PointedGaloisCover.toEtale x).obj A) (monodromyPointOnCover t A) F.obj) := by
  let V := (PointedGaloisCover.toEtale x).obj A
  let z := monodromyPointOnCover t A
  let Φ := (Ψ).over z
  let U : Over V := Over.mk (𝟙 V)
  let z' : Φ.fiber.obj U :=
    ⟨by exact z, by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]; simp [U]; rfl⟩
  let P := (Functor.const (Over V)ᵒᵖ).obj M
  let η := toSheafify ((J).over V) P
  have : IsIso (Φ.toPresheafFiber U z' P) := by
    apply (isIso_comp_right_iff _ (Sites.constantPresheafFiberIso Φ M).hom).mp
    rw [Sites.constantPresheafFiberIso_ι]
    infer_instance
  have : IrreducibleSpace U.left.left := A.irreducibleSpace hX
  have : IsIso (η.app (op U)) := (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_toSheafify_over_const_app R M U)
  have : IsIso (Φ.presheafFiber.map η) := by dsimp only [η]; infer_instance
  let Q := sheafify ((J).over V) P
  have : IsIso (Φ.toPresheafFiber U z' Q) :=
    iso_germ_transfer _ _ _ _ (Φ.toPresheafFiber_naturality η U z')
  have : IsIso (Φ.toPresheafFiber U z' ((constantSheaf ((J).over V) (D)).obj M).obj) :=
    inferInstanceAs (IsIso (Φ.toPresheafFiber U z' Q))
  have : IsIso (Φ.toPresheafFiber U z' ((Over.forget V).op ⋙ F.obj)) :=
    iso_germ_transfer _ _ _ _ (Φ.toPresheafFiber_naturality e.hom.hom U z')
  have comp : Φ.toPresheafFiber U z' ((Over.forget V).op ⋙ F.obj) ≫
      ((Ψ).localizedPresheafFiberIso z (D)).hom.app F.obj = (Ψ).toPresheafFiber V z F.obj :=
    Functor.Final.ι_colimitIso_hom (GrothendieckTopology.Point.overElements (Ψ) z).op
      ((Functor.Elements.π (Ψ).fiber).op ⋙ F.obj) (op (Functor.elementsMk _ U z'))
  change IsIso ((Ψ).toPresheafFiber V z F.obj)
  rw [← comp]
  infer_instance

include hX in
/-- The canonical path comparison from pointed-cover sections to the geometric
stalk is an isomorphism for a finite-type locally constant module sheaf. -/
theorem isIso_monodromyToGeometricStalk (F : Sheaf (J) (D))
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R (J) F) :
    IsIso (monodromyToGeometricStalk t F.obj) := by
  obtain ⟨A,M,_,⟨e⟩⟩ := trivializedByPointedGaloisCovers hX x R F hF
  have : IsIso (colimit.ι ((monodromyDiagram x).obj F.obj) (op A)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_colimit_ι_monodromyDiagram hX e)
  apply (isIso_comp_left_iff (colimit.ι ((monodromyDiagram x).obj F.obj) (op A)) _).mp
  rw [ι_monodromyToGeometricStalk t F.obj A]
  exact isIso_germ_splitCover hX t e

end DimensionGrowth.Deligne
