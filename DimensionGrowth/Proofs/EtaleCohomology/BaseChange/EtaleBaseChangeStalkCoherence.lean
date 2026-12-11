/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDirectImageStalkGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange

/-! The geometric stalk formulas for the adjunction and composition of étale
inverse images used in the base change comparison of SGA 4 XII, §4. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.AffineEtaleStalk
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω] {X Y Z : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "Sh" X:arg => Sheaf (Scheme.smallEtaleTopology X) M
/-- Inverse and direct image of module sheaves on the small étale sites. -/
abbrev smallEtaleModuleAdjunction {D T : Scheme.{0}} (f : D ⟶ T) (R : Type) [CommRing R] :=
  (etaleBaseChange f).sheafAdjunctionContinuous (ModuleCat.{0} R) T.smallEtaleTopology D.smallEtaleTopology
local notation "A" f:arg => smallEtaleModuleAdjunction f R
local notation "PB" f:arg => arithmeticPullback f M
local notation "P" p:arg => Scheme.pointSmallEtale p
local notation "I" p:arg f:arg q:arg h:arg => arithmeticPointStalkIso («A» := M) p f q h

/-- The germ map from a direct image is induced on stalks by the adjunction counit. -/
theorem directImageGerm_eq_counit (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hy : x ≫ f = y) (F : Sh X) : directImageGerm f x y hy F =
      (I x f y hy).inv.app ((push f R).obj F) ≫ (P x).sheafFiber.map ((A f).counit.app F) := by
  let G := (push f R).obj F
  let H := (PB f).obj G
  let m := (A f).counit.app F
  apply (P y).presheafFiber_hom_ext
  intro V z
  let W := (etaleBaseChange f).obj V
  let v := arithmeticPointLift x f y hy V z
  have un : (P y).toPresheafFiber V z G.obj ≫ (I x f y hy).inv.app G =
      ((A f).unit.app G).hom.app (op V) ≫ (P x).toPresheafFiber W v H.obj :=
    (P x).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app _ (arithmeticPointFiberIso x f y hy) M G V z
  have triv : ((A f).unit.app G).hom.app (op V) ≫ m.hom.app (op W) = 𝟙 _ :=
    congrArg (fun t : G ⟶ G ↦ t.hom.app (op V)) ((A f).right_triangle_components F)
  change (P y).toPresheafFiber V z G.obj ≫ directImageGerm f x y hy F = (P y).toPresheafFiber V z G.obj ≫ (I x f y hy).inv.app G ≫ (P x).sheafFiber.map m
  rw [directImageGerm_section f x y hy F V z,←Category.assoc,un,Category.assoc]
  erw [(P x).toPresheafFiber_naturality m.hom W v]
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) triv).trans (Category.id_comp _))).symm

variable (a : X ⟶ Y) (f : Y ⟶ Z)
local notation "siteComp" => MorphismProperty.Over.pullbackComp («P» := @Etale) (Q := ⊤) a f

/-- The section of the unit for a composite inverse image agrees with the successive units. -/
theorem pullbackComp_unit_section (F : Sh Z) (V : Z.Etale) :
    ((A (a ≫ f)).unit.app F).hom.app (op V) ≫ ((arithmeticPullbackComp M a f).hom.app F).hom.app
      (op ((etaleBaseChange (a ≫ f)).obj V)) =
    ((A f).unit.app F).hom.app (op V) ≫ ((A a).unit.app ((PB f).obj F)).hom.app (op ((etaleBaseChange f).obj V)) ≫
      ((PB a).obj ((PB f).obj F)).obj.map ((siteComp).hom.app V).op := by
  let e : etaleBaseChange f ⋙ etaleBaseChange a ≅ etaleBaseChange (a ≫ f) := (siteComp).symm
  have w := unit_conjugateEquiv ((A f).comp (A a)) (A (a ≫ f))
    (Functor.sheafPullbackComp' e M Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology).inv F
  rw [Functor.conjugateEquiv_sheafPullbackComp'_inv] at w
  exact (congrArg (fun t : F ⟶ (push (a ≫ f) R).obj ((PB a).obj ((PB f).obj F)) ↦ t.hom.app (op V)) w).symm.trans (Category.assoc _ _ _)

variable (p : Spec (.of Ω) ⟶ X) (q : Spec (.of Ω) ⟶ Y) (r : Spec (.of Ω) ⟶ Z)
  (h : p ≫ a = q) (k : q ≫ f = r) (l : p ≫ (a ≫ f) = r)

/-- Lifting a geometric point through a composite agrees with successive lifts. -/
theorem pointLift_comp (V : Z.Etale) (z : (P r).fiber.obj V) :
    (P p).fiber.map ((siteComp).hom.app V) (arithmeticPointLift p (a ≫ f) r l V z) =
    arithmeticPointLift p a q h _ (arithmeticPointLift q f r k V z) := by
  let n := arithmeticPointLift p (a ≫ f) r l V z
  let v := arithmeticPointLift q f r k V z
  let u := ((siteComp).hom.app V).left
  have p₁ : u ≫ pullback.fst (pullback.snd V.hom f) a ≫ pullback.fst V.hom f =
      pullback.fst V.hom (a ≫ f) := MorphismProperty.Over.pullbackComp_left_fst_fst a f V
  have p₂ : u ≫ pullback.snd (pullback.snd V.hom f) a = pullback.snd V.hom (a ≫ f) :=
    MorphismProperty.Over.w ((siteComp).hom.app V)
  have pn : n.left ≫ pullback.snd V.hom (a ≫ f) = p := Over.w n
  apply Over.OverMorphism.ext
  change n.left ≫ u = pullback.lift v.left p _
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    change (n.left ≫ u) ≫ pullback.fst (pullback.snd V.hom f) a = pullback.lift z.left q _
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,p₁,pullback.lift_fst]
      exact pullback.lift_fst ..
    · rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc u,p₂,
        ← Category.assoc,pn,pullback.lift_snd,h]
  · change (n.left ≫ u) ≫ pullback.snd (pullback.snd V.hom f) a = _
    rw [Category.assoc,p₂,pullback.lift_snd,pn]

/-- Compatibility of the geometric stalk isomorphisms with composition of inverse images. -/
theorem pointStalk_pullbackComp (F : Sh Z) :
    (I p (a ≫ f) r l).inv.app F ≫ (P p).sheafFiber.map ((arithmeticPullbackComp M a f).hom.app F) =
      (I q f r k).inv.app F ≫ (I p a q h).inv.app ((PB f).obj F) := by
  apply (P r).presheafFiber_hom_ext
  intro V z
  let U := (etaleBaseChange (a ≫ f)).obj V
  let t := arithmeticPointLift p (a ≫ f) r l V z
  let m := (arithmeticPullbackComp M a f).hom.app F
  rw [←Category.assoc,←Category.assoc]
  erw [(P p).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app _ (arithmeticPointFiberIso p (a ≫ f) r l),
       (P q).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app _ (arithmeticPointFiberIso q f r k)]
  rw [Category.assoc]
  erw [(P p).toPresheafFiber_naturality m.hom U t]
  rw [←Category.assoc,pullbackComp_unit_section,Category.assoc,Category.assoc]
  erw [(P p).toPresheafFiber_w,pointLift_comp a f p q r h k l,Category.assoc,
    (P p).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app _ (arithmeticPointFiberIso p a q h)]
  rfl

end DimensionGrowth.EtaleBaseChange
