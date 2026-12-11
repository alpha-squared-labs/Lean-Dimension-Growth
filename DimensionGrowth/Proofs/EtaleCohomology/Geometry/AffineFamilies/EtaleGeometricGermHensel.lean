/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierZariskiGerms
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Lifts

/-! Hensel lifting in the actual geometric stalk of the structure sheaf
on the small étale site. A polynomial and a simple root in the geometric
point field give a root on a single pointed standard étale refinement. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Polynomial IsLocalRing
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "O" => etaleRingSections X
local notation "G" => etaleCartierRingGerm s

/-- Evaluation in the field of the specified geometric point. -/
def geometricGermEvaluation : G →+* Ω :=
  (etaleRingGermEvaluation s ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom

private theorem evaluation_on_neighbourhood (U : X.Etale) (x : (Φ).fiber.obj U) :
    (geometricGermEvaluation s).comp ((Φ).toPresheafFiber U x (O)).hom =
      (x.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom := by
  have eq := (Φ).toPresheafFiber_presheafFiberDesc (P := O) (fun _ y ↦ y.left.appTop)
    (fun {_ _} a y ↦ (Scheme.Hom.comp_appTop y.left a.left).symm) U x
  exact congrArg (fun h ↦ (h ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) eq

theorem geometricGerm_isUnit_iff (b : G) : IsUnit b ↔ geometricGermEvaluation s b ≠ 0 := by
  refine ⟨fun h ↦ (h.map (geometricGermEvaluation s)).ne_zero, ?_⟩
  obtain ⟨U,_,x,a,rfl⟩ := affineRingGermRepresentative s (O) b
  intro nz
  have h : (x.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) a ≠ 0 := by
    rwa [← show (x.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) a =
      geometricGermEvaluation s ((Φ).toPresheafFiber U x (O) a) from
        DFunLike.congr_fun (evaluation_on_neighbourhood s U x).symm a] at nz
  have unit : IsUnit (x.left.appTop a) :=
    (isUnit_map_iff (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv _).mp (isUnit_iff_ne_zero.mpr h)
  have pre : x.left ⁻¹ᵁ U.left.basicOpen a = ⊤ := (x.left.preimage_basicOpen_top a).trans ((Spec (.of Ω)).basicOpen_of_isUnit unit)
  apply etaleRingGerm_isUnit_of_zariski
  apply (U.left.mem_basicOpen' a ⟨x.left (default : Spec (.of Ω)),trivial⟩).mp
  change (default : Spec (.of Ω)) ∈ x.left ⁻¹ᵁ U.left.basicOpen a
  exact pre.ge trivial

private abbrev stageGerm (U : (affinePointedEtale s).FullSubcategory) :
    Γ(U.obj.obj.left,⊤) →+* G := ((Φ).toPresheafFiber U.obj.obj U.obj.val (O)).hom

private theorem monic_representative (f : Polynomial G) (hf : f.Monic) :
    ∃ (U : (affinePointedEtale s).FullSubcategory) (q : Polynomial Γ(U.obj.obj.left,⊤)),
      q.Monic ∧ q.map (stageGerm s U) = f := by
  classical
  have rep (n : ℕ) : ∃ (U : (affinePointedEtale s).FullSubcategory) (b : Γ(U.obj.obj.left,⊤)),
      stageGerm s U b = f.coeff n := by
    obtain ⟨V,hV,x,b,eq⟩ := affineRingGermRepresentative s (O) (f.coeff n)
    exact ⟨⟨Functor.elementsMk _ V x,hV⟩,b,eq⟩
  choose U b rep using rep
  obtain ⟨V,hV⟩ := IsCofiltered.inf_objs_exists (f.support.image U)
  have lifts : f ∈ Polynomial.lifts (stageGerm s V) := by
    apply (f.lifts_iff_coeff_lifts).mpr
    intro n
    by_cases hn : n ∈ f.support
    · let g := (hV (Finset.mem_image_of_mem U hn)).some.hom
      refine ⟨(O).map g.hom.op (b n), ?_⟩
      change (Φ).toPresheafFiber V.obj.obj V.obj.val (O) ((O).map g.hom.op (b n)) = _
      rw [(Φ).toPresheafFiber_w_apply,g.map_val]
      exact rep n
    · exact ⟨0,(map_zero _).trans (notMem_support_iff.mp hn).symm⟩
  obtain ⟨q,eq,_,monic⟩ := lifts_and_natDegree_eq_and_monic lifts hf
  exact ⟨V,q,monic,eq⟩

/-- A pointed étale algebra over an affine neighbourhood contributes its
elements to the geometric stalk, compatibly with both structure maps. -/
private theorem pointed_algebra_germ (U : X.Etale) [IsAffine U.left] (x : (Φ).fiber.obj U)
    (B : Type) [CommRing B] [Algebra Γ(U.left,⊤) B] [Algebra.Etale Γ(U.left,⊤) B]
    (v : B →+* Ω) (hv : v.comp (algebraMap Γ(U.left,⊤) B) =
      (x.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom) :
    ∃ g : B →+* G, g.comp (algebraMap Γ(U.left,⊤) B) = ((Φ).toPresheafFiber U x (O)).hom ∧
      (geometricGermEvaluation s).comp g = v := by
  let A := Γ(U.left,⊤)
  let i := CommRingCat.ofHom (algebraMap A B)
  have : Etale (Spec.map i) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let j := Spec.map i ≫ U.left.isoSpec.inv
  let t := Spec.map (CommRingCat.ofHom v)
  have fac : t ≫ j = x.left := by
    change Spec.map (CommRingCat.ofHom v) ≫ Spec.map i ≫ U.left.isoSpec.inv = _
    rw [← Category.assoc, ← Spec.map_comp]
    have h : i ≫ CommRingCat.ofHom v = x.left.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
      CommRingCat.hom_ext hv
    let l : Spec (.of Ω) ⟶ U.left := x.left
    rw [h,Spec.map_comp,Category.assoc,Scheme.isoSpec_inv_naturality l]
    rw [← Scheme.isoSpec_Spec_hom,← Category.assoc]
    simp [l]
  have : Etale U.hom := U.prop
  let V := Scheme.Etale.mk (j ≫ U.hom)
  let y : (Φ).fiber.obj V := Over.homMk t ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ U.hom) fac).trans (Over.w x)))
  let u : V ⟶ U := MorphismProperty.Over.homMk j rfl
  have uy : (Φ).fiber.map u y = x := Over.OverMorphism.ext fac
  let g := ((Φ).toPresheafFiber V y (O)).hom.comp (Scheme.ΓSpecIso (.of B)).inv.hom
  refine ⟨g,?_,?_⟩
  · have base : i ≫ (Scheme.ΓSpecIso (.of B)).inv = j.appTop := by
      show _ = (Spec.map i ≫ U.left.isoSpec.inv).appTop
      rw [Scheme.Hom.comp_appTop,Scheme.ΓSpecIso_inv_naturality]
      have hi : U.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso A).inv := by
        apply (cancel_mono (Scheme.ΓSpecIso A).hom).mp
        rw [Iso.inv_hom_id,← U.left.toSpecΓ_appTop,← Scheme.Hom.comp_appTop]
        simp
      rw [hi]
      rfl
    ext b
    change (Φ).toPresheafFiber V y (O) ((i ≫ (Scheme.ΓSpecIso (.of B)).inv) b) = _
    rw [base]
    exact ((Φ).toPresheafFiber_w_apply u y (O) b).trans
      (congrArg (fun a ↦ (Φ).toPresheafFiber U a (O) b) uy)
  · ext b
    have ev := DFunLike.congr_fun (evaluation_on_neighbourhood s V y)
      ((Scheme.ΓSpecIso (.of B)).inv b)
    change geometricGermEvaluation s ((Φ).toPresheafFiber V y (O) ((Scheme.ΓSpecIso (.of B)).inv b)) = v b
    rw [show geometricGermEvaluation s ((Φ).toPresheafFiber V y (O) ((Scheme.ΓSpecIso (.of B)).inv b)) =
      (t.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) ((Scheme.ΓSpecIso (.of B)).inv b) from ev]
    change ((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map (CommRingCat.ofHom v)).appTop ≫
      (Scheme.ΓSpecIso (.of Ω)).hom) b = _
    rw [← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl

/-- A simple root over the geometric point field lifts to the specified
root in the geometric étale stalk. -/
theorem geometricGerm_lift_simpleRoot (f : Polynomial G) (hf : f.Monic) (a : Ω)
    (root : f.eval₂ (geometricGermEvaluation s) a = 0)
    (simple : f.derivative.eval₂ (geometricGermEvaluation s) a ≠ 0) :
    ∃ b : G, f.IsRoot b ∧ geometricGermEvaluation s b = a := by
  obtain ⟨U,q,hq,rfl⟩ := monic_representative s f hf
  let V := U.obj.obj
  let x := U.obj.val
  let A := Γ(V.left,⊤)
  let e := geometricGermEvaluation s
  let θ := stageGerm s U
  let χ : A →+* Ω := e.comp θ
  let := χ.toAlgebra
  let D : StandardEtalePair A :=
    { f := q, monic_f := hq, g := q.derivative, cond := ⟨1,0,1,by simp only [mul_one,mul_zero,add_zero,pow_one]; rfl⟩ }
  have hD : D.HasMap a := by
    constructor
    · change q.eval₂ χ a = 0
      exact (eval₂_map ..).symm.trans root
    · apply isUnit_iff_ne_zero.mpr
      change q.derivative.eval₂ χ a ≠ 0
      simpa only [χ,θ,e,derivative_map,eval₂_map] using simple
  let v := D.lift a hD
  have aff : IsAffine V.left := U.property
  obtain ⟨g,hg,ev⟩ := pointed_algebra_germ s V x D.Ring v.toRingHom
    (v.comp_algebraMap.trans (evaluation_on_neighbourhood s V x))
  refine ⟨g D.X,?_,(DFunLike.congr_fun ev D.X).trans (D.lift_X a hD)⟩
  have hr := congrArg g D.hasMap_X.1
  change g (q.eval₂ (algebraMap A D.Ring) D.X) = g 0 at hr
  rw [map_zero] at hr
  change (q.map θ).eval (g D.X) = 0
  rw [eval_map,← show g.comp (algebraMap A D.Ring) = θ from hg]
  simpa only [← eval₂_map,eval₂_at_apply,eval_map] using hr

/-- Geometric étale structure-ring stalks are Henselian local rings. -/
theorem geometricGerm_henselian : HenselianLocalRing G := by
  classical
  let e := geometricGermEvaluation s
  have : Nontrivial G := e.domain_nontrivial
  have localRing : IsLocalRing G := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun b ↦ by
    by_cases hb : e b = 0
    · exact Or.inr ((geometricGerm_isUnit_iff s _).mpr (by change e (1-b) ≠ 0; simp [hb]))
    · exact Or.inl ((geometricGerm_isUnit_iff s b).mpr hb)
  have kernel (b : G) : b ∈ maximalIdeal G ↔ e b = 0 := by
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,geometricGerm_isUnit_iff,not_not]
  constructor
  intro f hf a root simple
  obtain ⟨b,hr,ev⟩ := geometricGerm_lift_simpleRoot s f hf (e a)
    (by rw [eval₂_at_apply]; exact (kernel _).mp root)
    (by rw [eval₂_at_apply]; exact (geometricGerm_isUnit_iff s _).mp simple)
  exact ⟨b,hr,(kernel _).mpr (by rw [map_sub,show e b = e a from ev,sub_self])⟩

attribute [local instance] geometricGerm_henselian

/-- The residue field embeds into the chosen separably closed geometric point field. -/
def geometricGermResidueEmbedding : ResidueField G →+* Ω :=
  Ideal.Quotient.lift _ (geometricGermEvaluation s) (fun b hb ↦ by
    by_contra h
    exact (show ¬IsUnit b from hb) ((geometricGerm_isUnit_iff s b).mpr h))

@[simp] theorem geometricGermResidueEmbedding_residue :
    (geometricGermResidueEmbedding s).comp (residue G) = geometricGermEvaluation s := rfl

/-- The residue field of the geometric étale stalk is separably closed. -/
theorem geometricGerm_residue_isSepClosed : IsSepClosed (ResidueField G) := by
  apply IsSepClosed.of_exists_root
  intro p hp irr sep
  let j := geometricGermResidueEmbedding s
  obtain ⟨a,root⟩ := IsSepClosed.exists_eval₂_eq_zero j p (degree_pos_of_irreducible irr).ne' sep
  obtain ⟨q,eq,_,monic⟩ := lifts_and_natDegree_eq_and_monic
    (p.mem_lifts_of_surjective (residue_surjective (R := G))) hp
  have ev : j.comp (residue G) = geometricGermEvaluation s := rfl
  have hr : q.eval₂ (geometricGermEvaluation s) a = 0 := by rwa [← ev,← eval₂_map,eq]
  have hd : q.derivative.eval₂ (geometricGermEvaluation s) a ≠ 0 := by
    rw [← ev,← eval₂_map,← derivative_map,eq]
    exact sep.eval₂_derivative_ne_zero j root
  obtain ⟨b,hb,_⟩ := geometricGerm_lift_simpleRoot s q monic a hr hd
  exact ⟨residue G b,by rw [← eq,eval_map_apply,hb,map_zero]⟩

end DimensionGrowth.EtaleCompactSections
