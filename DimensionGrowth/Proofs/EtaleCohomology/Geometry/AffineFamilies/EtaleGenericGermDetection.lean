/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionGerms
public import Mathlib.AlgebraicGeometry.FunctionField

/-! Faithfulness at a geometric generic point for maps into a locally
constant étale sheaf. Every nonempty étale neighbourhood meets that point. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

variable {S : Scheme.{0}} {R Ω : Type} [Ring R] [Field Ω] [IsSepClosed Ω]
  (p : Spec (.of Ω) ⟶ S) (gen : IsGenericPoint (p default) Set.univ)
local notation "Φ" => Scheme.pointSmallEtale p

include gen in
/-- A nonempty étale object has a lift of the given geometric generic
point, even when its image is a proper open subset of the base. -/
theorem genericPointLifts (U : S.Etale) (ne : Nonempty U.left) : Nonempty ((Φ).fiber.obj U) := by
  obtain ⟨v⟩ := ne
  have mem : p default ∈ Set.range U.hom :=
    (gen.mem_open_set_iff U.hom.isOpenMap.isOpen_range).mpr
      (by simpa using (show (Set.range U.hom).Nonempty from ⟨_,v,rfl⟩))
  obtain ⟨u,hu⟩ := mem
  obtain ⟨j,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective p rfl U ⟨u,hu⟩
  exact ⟨j⟩

include gen in
/-- A map of sheaves into a locally constant module sheaf is determined by
its action on the single geometric generic stalk. The source is arbitrary. -/
theorem genericStalkMap_injective (F G : Sheaf S.smallEtaleTopology (ModuleCat.{0} R))
    {P : ObjectProperty (ModuleCat.{0} R)} (lisse : G.IsLocallyConstantIn S.smallEtaleTopology P) :
    Function.Injective (fun a : F ⟶ G ↦ (Φ).sheafFiber.map a) := by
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
  obtain ⟨y⟩ := genericPointLifts p gen V ((bot_not_cover_iff V).mp hV)
  let s' := F.obj.map i.op s
  let germ := (Φ).toPresheafFiber V y G.obj
  have fromSection (a : F ⟶ G) : germ (a.hom.app (op V) s') =
      (Φ).sheafFiber.map a ((Φ).toPresheafFiber V y F.obj s') :=
    (ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality a.hom V y) s').symm
  have hg : germ (G.obj.map i.op t) = germ 0 := by
    change germ (G.obj.map i.op (a.hom.app U s - b.hom.app U s)) = _
    rw [map_sub, ← a.hom.naturality_apply, ← b.hom.naturality_apply, map_sub, map_zero]
    exact sub_eq_zero.mpr ((fromSection a).trans
      ((ConcreteCategory.congr_hom eq _).trans (fromSection b).symm))
  obtain ⟨W,j,w,_,hw⟩ := ((Φ).toPresheafFiber_eq_iff' V y (G.obj.map i.op t) 0).mp hg
  refine ⟨W,j,(bot_not_cover_iff W).mpr ⟨(Scheme.pointSmallEtaleFiberObjToPreimage p rfl w).val⟩,?_⟩
  simpa only [op_comp,Functor.map_comp_apply,map_zero] using hw

end DimensionGrowth.EtaleCompactSections
