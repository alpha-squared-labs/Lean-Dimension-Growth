/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericGermDetection
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquare
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Finiteness of sheaf morphisms into a finite locally constant coefficient
on a Noetherian parameter, allowing a restriction of its coefficient ring. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) (G : Sheaf S.smallEtaleTopology (ModuleCat.{0} L))
local notation "N" => (restrictCoeff S h).obj G
local notation "Φ" x:arg => Scheme.pointSmallEtale (geometricPoint x)
local notation "st" x:arg => (Φ x).sheafFiber (A := ModuleCat.{0} R)

/-- Generic stalks of all irreducible components detect maps into a locally
constant module sheaf even after restriction of coefficients. -/
theorem componentStalks_detect {P : ObjectProperty (ModuleCat.{0} L)}
    (lisse : G.IsLocallyConstantIn S.smallEtaleTopology P) :
    Function.Injective (fun v : F ⟶ (N) ↦ fun x : genericPoints S ↦ (st x.val).map v) := by
  intro a b eq
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply sub_eq_zero.mp
  let t := a.hom.app U s - b.hom.app U s
  apply section_eq_zero_of_dense_on G ((G.isLocallyConstantIn_iff P).mp lisse U.unop) t
  intro V i hV
  obtain ⟨v⟩ := (bot_not_cover_iff V).mp hV
  have dense : Dense (genericPoints S) := dense_iff_closure_eq.mpr genericPoints.closure
  obtain ⟨x,⟨y,hy⟩,hx⟩ := dense_iff_inter_open.mp dense (Set.range V.hom) V.hom.isOpenMap.isOpen_range ⟨_,v,rfl⟩
  let p := geometricPoint x
  obtain ⟨w,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective p rfl V
    ⟨y,hy.trans (geometricPoint_image x).symm⟩
  let s' := F.obj.map i.op s
  let germ := (Φ x).toPresheafFiber V w (N).obj
  have natural (c : F ⟶ (N)) : germ (c.hom.app (op V) s') = (st x).map c ((Φ x).toPresheafFiber V w F.obj s') :=
    (ConcreteCategory.congr_hom ((Φ x).toPresheafFiber_naturality c.hom V w) s').symm
  have hg : germ ((N).obj.map i.op t) = germ 0 := by
    change germ ((N).obj.map i.op (a.hom.app U s - b.hom.app U s)) = _
    rw [map_sub,← a.hom.naturality_apply,← b.hom.naturality_apply,map_sub,map_zero]
    exact sub_eq_zero.mpr ((natural a).trans ((ConcreteCategory.congr_hom (congrFun eq ⟨x,hx⟩) _).trans (natural b).symm))
  obtain ⟨W,j,w',_,hw⟩ := ((Φ x).toPresheafFiber_eq_iff' V w ((N).obj.map i.op t) 0).mp hg
  refine ⟨W,j,(bot_not_cover_iff W).mpr ⟨(Scheme.pointSmallEtaleFiberObjToPreimage p rfl w').val⟩,?_⟩
  simp only [op_comp,Functor.map_comp_apply,map_zero] at hw ⊢
  exact hw

/-- Morphisms form a finite set when generic stalks on both sides are finite
and the target is locally constant over its original coefficient ring. -/
theorem finiteHom_toRestrictedLocalSystem [IsNoetherian S] {P : ObjectProperty (ModuleCat.{0} L)}
    (lisse : G.IsLocallyConstantIn S.smallEtaleTopology P)
    (src : ∀ x : genericPoints S, Finite ↑((st x.val).obj F))
    (tgt : ∀ x : genericPoints S, Finite ↑((st x.val).obj (N))) : Finite (F ⟶ (N)) := by
  have : Finite (genericPoints S) := genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := S))
  have finiteMaps (x : genericPoints S) : Finite ((st x.val).obj F ⟶ (st x.val).obj (N)) := by
    have := src x
    have := tgt x
    exact Finite.of_injective (fun f : (st x.val).obj F ⟶ (st x.val).obj (N) ↦
      (fun y : (st x.val).obj F ↦ f y)) (fun _ _ h' ↦ ModuleCat.hom_ext (LinearMap.ext (congrFun h')))
  exact Finite.of_injective _ (componentStalks_detect h F G lisse)

end DimensionGrowth.EndpointOrthogonality
