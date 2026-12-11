module
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiber
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.Basic
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.SmallEtaleBaseChange
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSitesLimits
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Basic
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Basic

public import StacksCore.Tactic.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.ElementsColimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.ElementsColimitUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Sweep.EtaleStalkFunctor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.BaseChangeFiber
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SitePoint

/-!
# BasicUnconditional

Stronger forms of declarations of
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Basic`, stated as separate
declarations beside the ones there: over more general coefficient universes, or with inputs that
are carried there as hypotheses discharged, together with the new results built on them.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology

universe u v w r

namespace CategoryTheory.GrothendieckTopology.Point

open Opposite

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category.{v} A] [HasColimitsOfSize.{w, w} A]

end

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category.{v} A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]

end

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (q : Point.{w} K) (u : C ⥤ D) [RepresentablyFlat u]
  [u.IsContinuous J K] (hu : CoverPreserving J K u)
  [InitiallySmall.{w} (u ⋙ q.fiber).Elements]
  {A : Type*} [Category.{v} A] [HasProducts.{w} A]
  [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [HasColimitsOfSize.{w, w} A]

end CategoryTheory.GrothendieckTopology.Point

namespace AlgebraicGeometry

/-- Pull a section over `V` back to an étale neighborhood `U` mapping to the base change
of `V`. -/
public def pullbackSectionAlongUniv (B : BigEtaleSite.{u})
    {S T : B.Scheme} (f : T ⟶ S)
    (F : Sheaf (SmallEtale.topology B S.obj S.property) (Type (max (u + 1) v)))
    (V : SmallEtale B S.obj S.property) (U : SmallEtale B T.obj T.property)
    (a : U ⟶ (smallEtaleBaseChange B f).obj V) :
    F.obj.obj (Opposite.op V) →
      (((smallEtaleBaseChange B f).sheafPullback (Type (max (u + 1) v))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).obj F).obj.obj (Opposite.op U) :=
  fun t =>
    let η := (((smallEtaleBaseChange B f).sheafAdjunctionContinuous (Type (max (u + 1) v))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).unit.app F).hom.app (Opposite.op V)
    let ρ := (((smallEtaleBaseChange B f).sheafPullback (Type (max (u + 1) v))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).obj F).obj.map a.op
    ρ (η t)

/-- **Stacks 03Q1.** Pullback of an étale sheaf commutes naturally with taking stalks at a
geometric point. -/
@[sga "4½ Arcata 2.3.3" "(f^*F)_x̄ = F_f(x̄)"]
public def smallEtalePullbackStalkIsoUniv (B : BigEtaleSite.{u})
    {S T : B.Scheme} (f : T ⟶ S) (x : GeometricPoint T.obj) :
    (smallEtaleBaseChange B f).sheafPullback (Type (max (u + 1) v))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property) ⋙
      etaleStalkFunctor.{u, max (u + 1) v} B T.obj T.property x ≅
    etaleStalkFunctor.{u, max (u + 1) v} B S.obj S.property (x.map (B.inclusion.map f)) := by
  let J := SmallEtale.topology B S.obj S.property
  let K := SmallEtale.topology B T.obj T.property
  let u := smallEtaleBaseChange B f
  let p := geometricPointSitePoint B S.obj S.property (x.map (B.inclusion.map f))
  let q := geometricPointSitePoint B T.obj T.property x
  haveI : PreservesLimitsOfShape (Discrete PEmpty.{1}) u :=
    Functor.preservesLimitsOfShape_pempty_of_isTerminal u
      (SmallEtale.finalIsTerminal B S.obj S.property)
      ((SmallEtale.finalIsTerminal B S.obj S.property).isTerminalObj u)
  letI : HasFiniteLimits (SmallEtale B S.obj S.property) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI : PreservesFiniteLimits u := preservesFiniteLimits_of_preservesTerminal_and_pullbacks u
  letI : RepresentablyFlat u := flat_of_preservesFiniteLimits u
  let hcover : CoverPreserving J K u := CoverPreserving.of_isContinuous u J K
  let eFiber : geometricPointFiber B S.obj S.property (x.map (B.inclusion.map f)) ≅
      u ⋙ geometricPointFiber B T.obj T.property x :=
    geometricPointFiberBaseChangeIso B f x
  let eElements := CategoryOfElements.equivalenceOfNatIso
    (C := SmallEtale B S.obj S.property)
    (P := geometricPointFiber B S.obj S.property (x.map (B.inclusion.map f)))
    (Q := u ⋙ geometricPointFiber B T.obj T.property x) eFiber
  haveI : InitiallySmall.{u}
      (u ⋙ geometricPointFiber B T.obj T.property x).Elements := by
    have hModel : Functor.Initial (fromInitialModel.{u} p.fiber.Elements) := inferInstance
    have hEquiv : eElements.functor.IsEquivalence := eElements.isEquivalence_functor
    exact ⟨_, inferInstance, fromInitialModel.{u} p.fiber.Elements ⋙ eElements.functor,
      @Functor.initial_comp_equivalence _ _ _ _ _ _
        (fromInitialModel.{u} p.fiber.Elements) eElements.functor hModel hEquiv⟩
  haveI : InitiallySmall.{u} (u ⋙ q.fiber).Elements := by
    change InitiallySmall.{u} (u ⋙ geometricPointFiber B T.obj T.property x).Elements
    infer_instance
  letI : HasColimitsOfShape p.fiber.Elementsᵒᵖ (Type (max (u + 1) v)) :=
    hasColimitsOfShape_geometricPointFiber B S.obj S.property (x.map (B.inclusion.map f))
  letI : HasColimitsOfShape
      (u ⋙ geometricPointFiber B T.obj T.property x).Elementsᵒᵖ (Type (max (u + 1) v)) :=
    hasColimitsOfShape_of_finallySmall _ (Type (max (u + 1) v))
  let eStalk := CategoryOfElements.sheafColimIsoOfNatIsoGeneral.{_, _, _, max (u + 1) v} J eFiber
  let eComap := q.sheafFiberComapIso u hcover (Type (max (u + 1) v))
  change (u.sheafPullback (Type (max (u + 1) v)) J K ⋙ q.sheafFiber) ≅ p.sheafFiber
  exact eComap.symm ≪≫ eStalk.symm

/-- **Stacks 03Q1.** The comparison sends the germ of a section pulled back to a pointed
étale neighborhood to the germ of the original section. -/
public theorem smallEtalePullbackStalkIso_germ_univ (B : BigEtaleSite.{u})
    {S T : B.Scheme} (f : T ⟶ S) (x : GeometricPoint T.obj)
    (F : Sheaf (SmallEtale.topology B S.obj S.property) (Type (max (u + 1) v)))
    (U : (geometricPointFiber B T.obj T.property x).Elements)
    (V : (geometricPointFiber B S.obj S.property
      (x.map (B.inclusion.map f))).Elements)
    (a : U.obj ⟶ (smallEtaleBaseChange B f).obj V.obj)
    (ha : U.val.val ≫ (SmallEtale.toScheme B T.obj T.property).map a ≫
        B.inclusion.map (pullback.fst V.obj.obj.hom f) = V.val.val)
    (t : F.obj.obj (Opposite.op V.obj)) :
    ((smallEtalePullbackStalkIsoUniv B f x).hom.app F)
      ((colimit.ι
        ((Functor.Elements.π (geometricPointFiber B T.obj T.property x)).op ⋙
          (((smallEtaleBaseChange B f).sheafPullback (Type (max (u + 1) v))
            (SmallEtale.topology B S.obj S.property)
            (SmallEtale.topology B T.obj T.property)).obj F).obj)
        (Opposite.op U)) (pullbackSectionAlongUniv B f F V.obj U.obj a t)) =
      (colimit.ι
        ((Functor.Elements.π (geometricPointFiber B S.obj S.property
          (x.map (B.inclusion.map f)))).op ⋙ F.obj)
        (Opposite.op V)) t := by
  let J := SmallEtale.topology B S.obj S.property
  let K := SmallEtale.topology B T.obj T.property
  let u := smallEtaleBaseChange B f
  let p := geometricPointSitePoint B S.obj S.property (x.map (B.inclusion.map f))
  let q := geometricPointSitePoint B T.obj T.property x
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) u :=
    Functor.preservesLimitsOfShape_pempty_of_isTerminal u
      (SmallEtale.finalIsTerminal B S.obj S.property)
      ((SmallEtale.finalIsTerminal B S.obj S.property).isTerminalObj u)
  have : HasFiniteLimits (SmallEtale B S.obj S.property) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits u := preservesFiniteLimits_of_preservesTerminal_and_pullbacks u
  have : RepresentablyFlat u := flat_of_preservesFiniteLimits u
  let hcover : CoverPreserving J K u := CoverPreserving.of_isContinuous u J K
  let eFiber : p.fiber ≅ u ⋙ q.fiber := geometricPointFiberBaseChangeIso B f x
  let eElements := CategoryOfElements.equivalenceOfNatIso eFiber
  have : InitiallySmall.{u} (u ⋙ q.fiber).Elements := by
    have hModel : Functor.Initial (fromInitialModel.{u} p.fiber.Elements) := inferInstance
    have hEquiv : eElements.functor.IsEquivalence := eElements.isEquivalence_functor
    exact ⟨_, inferInstance, fromInitialModel.{u} p.fiber.Elements ⋙ eElements.functor,
      @Functor.initial_comp_equivalence _ _ _ _ _ _
        (fromInitialModel.{u} p.fiber.Elements) eElements.functor hModel hEquiv⟩
  have : HasColimitsOfShape p.fiber.Elementsᵒᵖ (Type (max (u + 1) v)) :=
    hasColimitsOfShape_geometricPointFiber B S.obj S.property (x.map (B.inclusion.map f))
  have : HasColimitsOfShape (u ⋙ q.fiber).Elementsᵒᵖ (Type (max (u + 1) v)) :=
    hasColimitsOfShape_of_finallySmall _ (Type (max (u + 1) v))
  let eComap := q.sheafFiberComapIso u hcover (Type (max (u + 1) v))
  let eStalk := CategoryOfElements.sheafColimIsoOfNatIsoGeneral.{_, _, _, max (u + 1) v} J eFiber
  change ((eComap.symm ≪≫ eStalk.symm).hom.app F)
      (colimit.ι ((Functor.Elements.π q.fiber).op ⋙
        ((u.sheafPullback (Type (max (u + 1) v)) J K).obj F).obj)
        (Opposite.op U) (pullbackSectionAlongUniv B f F V.obj U.obj a t)) =
    colimit.ι ((Functor.Elements.π p.fiber).op ⋙ F.obj) (Opposite.op V) t
  have hpoint : q.fiber.map a U.val = eFiber.hom.app V.obj V.val := by
    apply (geometricPointFiberBaseChangeEquiv B f x V.obj).symm.injective
    change (geometricPointFiberBaseChangeEquiv B f x V.obj).symm (q.fiber.map a U.val) =
      (geometricPointFiberBaseChangeEquiv B f x V.obj).symm
        (geometricPointFiberBaseChangeEquiv B f x V.obj V.val)
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    change (U.val.val ≫ (SmallEtale.toScheme B T.obj T.property).map a) ≫
      eqToHom (smallEtaleBaseChange_toScheme_obj_eq B f V.obj) ≫
        B.inclusion.map (pullback.fst V.obj.obj.hom f) = V.val.val
    simpa using ha
  let G := (u.sheafPullback (Type (max (u + 1) v)) J K).obj F
  let η := ((u.sheafAdjunctionContinuous (Type (max (u + 1) v)) J K).unit.app F).hom.app
    (Opposite.op V.obj)
  have hstalk := CategoryOfElements.ι_sheafColimIsoOfNatIso_hom_general J eFiber F V
  have hcomap := Point.toSheafFiber_sheafFiberComapIso_hom q u hcover F V.obj
    (eFiber.hom.app V.obj V.val)
  have hw := q.toPresheafFiber_w a U.val G.obj
  rw [hpoint] at hw
  have h : η ≫ G.obj.map a.op ≫ q.toPresheafFiber U.obj U.val G.obj =
      p.toPresheafFiber V.obj V.val F.obj ≫ eStalk.hom.app F ≫ eComap.hom.app F :=
    (congrArg (fun k => η ≫ k) hw).trans
      (hcomap.symm.trans
        (((congrArg (fun k => k ≫ eComap.hom.app F) hstalk).symm).trans
          (Category.assoc _ _ _)))
  let E := eStalk ≪≫ eComap
  have h' : η ≫ G.obj.map a.op ≫ q.toPresheafFiber U.obj U.val G.obj =
      p.toPresheafFiber V.obj V.val F.obj ≫ E.hom.app F := h
  have hh : (η ≫ G.obj.map a.op ≫ q.toPresheafFiber U.obj U.val G.obj) ≫
      E.inv.app F = p.toPresheafFiber V.obj V.val F.obj :=
    (congrArg (fun k => k ≫ E.inv.app F) h').trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => p.toPresheafFiber V.obj V.val F.obj ≫ k) (E.hom_inv_id_app F)).trans
          (Category.comp_id _)))
  exact congrArg (fun k => k t) hh

end AlgebraicGeometry

end
