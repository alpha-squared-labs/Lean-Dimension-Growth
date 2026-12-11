/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyStrictFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections

/-! Injectivity of ordinary specialization for constant coefficients at points
in the closure of the generic member. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X U : Scheme.{0}} (j : U ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "adjJ" => (etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology

private theorem unit_stalk_mono_on_image {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ U)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    Mono ((Scheme.pointSmallEtale (y ≫ j)).sheafFiber.map ((adjJ).unit.app F)) := by
  let a := (adjJ).unit.app F
  let P := (Scheme.pointSmallEtale y).sheafFiber (A := M)
  have : IsSplitMono ((arithmeticPullback j M).map a) := ⟨⟨(adjJ).counit.app _,(adjJ).left_triangle_components F⟩⟩
  let e := arithmeticPullbackStalk j M y
  let h : Arrow.mk (P.map ((arithmeticPullback j M).map a)) ≅
      Arrow.mk ((Scheme.pointSmallEtale (y ≫ j)).sheafFiber.map a) :=
    Arrow.isoMk (e.app F) (e.app _) (e.hom.naturality a).symm
  exact ((MorphismProperty.monomorphisms M).arrow_mk_iso_iff h).mp (inferInstanceAs (Mono (P.map ((arithmeticPullback j M).map a))))

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (N : ModuleCat.{0} R)
local notation "constN" => (constantSheaf X.smallEtaleTopology M).obj N
local notation "constSec" => toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)
local notation "pointS" => Scheme.pointSmallEtale s

private theorem constant_germ_formula (W : X.Etale) (b : (pointS).fiber.obj W) (a : N) :
    (pointS).toPresheafFiber W b (constN).obj ((constSec).app (op W) a) =
      ((pointS).sheafFiberConstantSheafIso N).inv a := by
  apply ((pointS).sheafFiberConstantSheafIso N).toLinearEquiv.injective
  exact (ConcreteCategory.congr_hom ((pointS).toSheafify_toPresheafFiber_sheafFiberConstantSheafIso_hom N W b) a).trans
    (((pointS).sheafFiberConstantSheafIso N).toLinearEquiv.apply_symm_apply a).symm

/-- Distinct constant germs stay distinct after restriction whenever every
open neighbourhood of the point meets the image of the generic member. -/
theorem constantUnit_stalk_mono (dense : s default ∈ closure (Set.range j)) :
    Mono ((pointS).sheafFiber.map ((adjJ).unit.app (constN))) := by
  let B := (EtaleBaseChange.push j R).obj ((arithmeticPullback j M).obj (constN))
  let φ : (constN) ⟶ B := (adjJ).unit.app (constN)
  let b : (pointS).fiber.obj (baseObject X) := Over.homMk s (Category.comp_id _)
  let e := (pointS).sheafFiberConstantSheafIso N
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a a' eq
  obtain ⟨n,rfl⟩ := e.symm.toLinearEquiv.surjective a
  obtain ⟨n',rfl⟩ := e.symm.toLinearEquiv.surjective a'
  let sec (n : N) := φ.hom.app (op (baseObject X)) ((constSec).app (op (baseObject X)) n)
  have germ (n : N) : (pointS).sheafFiber.map φ (e.inv n) =
      (pointS).toPresheafFiber (baseObject X) b B.obj (sec n) := by
    rw [← constant_germ_formula s N (baseObject X) b n]
    exact (pointS).toPresheafFiber_naturality_apply φ.hom _ _ _
  obtain ⟨W,u,v,_,eqW⟩ := ((pointS).toPresheafFiber_eq_iff' (baseObject X) b (sec n) (sec n')).mp
    ((germ n).symm.trans (eq.trans (germ n')))
  have mem := (Scheme.pointSmallEtaleFiberObjToPreimage s rfl v).property
  obtain ⟨_,⟨w,hw⟩,⟨y,hy⟩⟩ := (mem_closure_iff.mp dense) (Set.range W.hom) W.hom.isOpenMap.isOpen_range ⟨_,mem⟩
  let p := geometricPoint y
  obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom (p ≫ j) w (by
    simpa [p,Scheme.Hom.comp_apply] using hw.trans hy.symm)
  let v' : (Scheme.pointSmallEtale (p ≫ j)).fiber.obj W := Over.homMk l hl
  let Ψ := Scheme.pointSmallEtale (p ≫ j)
  have rest (a : N) : B.obj.map u.op (sec a) =
      φ.hom.app (op W) ((constSec).app (op W) a) := by
    rw [← φ.hom.naturality_apply]
    exact congrArg (φ.hom.app (op W)) (constantSection_restrict N u a)
  rw [rest,rest] at eqW
  have ge := congrArg (fun k ↦ Ψ.toPresheafFiber W v' B.obj k) eqW
  rw [← Ψ.toPresheafFiber_naturality_apply,← Ψ.toPresheafFiber_naturality_apply] at ge
  have h := (ModuleCat.mono_iff_injective _).mp (unit_stalk_mono_on_image j p (constN)) ge
  rw [constant_germ_formula,constant_germ_formula] at h
  exact congrArg e.inv (((Ψ.sheafFiberConstantSheafIso N).symm.toLinearEquiv.injective) h)

end DimensionGrowth.EtaleNearbyCycles
