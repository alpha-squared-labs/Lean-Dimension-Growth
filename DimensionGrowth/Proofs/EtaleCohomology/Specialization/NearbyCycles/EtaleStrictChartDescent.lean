/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSectionDetection
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisChartGluing
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! Descent of relations on a fixed affine étale chart. This supplies the
overlap test for gluing sections on a strict local fibre. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}} [IsAffine X]
    (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X)) (lim : IsLimit c)
    [aff : ∀ i : J, IsAffine (D.obj i).left]
    {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
attribute [local instance] IsCofiltered.isConnected

include lim aff in
/-- For an affine test scheme over the base, an open containing the
image of its limit pullback contains the image at some stage. -/
theorem etaleLimit_range_on_chart {U : Scheme.{0}} [IsAffine U] (u : U ⟶ X) (O : U.Opens)
    (cover : Set.range (pullback.fst u c.pt.hom) ⊆ (O : Set U)) :
    ∃ i : J, Set.range (pullback.fst u (D.obj i).hom) ⊆ (O : Set U) := by
  let B := (D ⋙ Scheme.Etale.forget X) ⋙ Over.pullback u
  let L := B ⋙ Over.forget U
  let A := (Over.pullback u).mapCone c
  let C := (Over.forget U).mapCone A
  have lc : IsLimit C := isLimitOfPreserves (Over.forget U) (isLimitOfPreserves (Over.pullback u) lim)
  have hl (i : J) : IsAffine (L.obj i) := by
    change IsAffine (pullback (show (D.obj i).left ⟶ X from (D.obj i).hom) u)
    have : IsAffine (D.obj i).left := aff i
    infer_instance
  have : ∀ i : J, CompactSpace (L.obj i) := fun i ↦ by have := hl i; infer_instance
  have : ∀ {i j : J} (v : i ⟶ j), IsAffineHom (L.map v) := fun {_ _} v ↦ isAffineHom_of_isAffine (L.map v)
  have ray : Set.range A.pt.hom ⊆ (O : Set U) := by
    rintro _ ⟨y,rfl⟩
    exact cover ⟨(pullbackSymmetry c.pt.hom u).hom y,congrArg (fun m ↦ m y) (pullbackSymmetry_hom_comp_fst c.pt.hom u)⟩
  let i : J := Classical.arbitrary J
  have full : C.π.app i ⁻¹ᵁ ((B.obj i).hom ⁻¹ᵁ O) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage]
    change ((A.π.app i).left ≫ (B.obj i).hom) ⁻¹ᵁ O = ⊤
    rw [Over.w]
    exact top_unique fun z _ ↦ ray ⟨z,rfl⟩
  obtain ⟨j,v,stage⟩ := AlgebraicGeometry.exists_map_eq_top L C lc _ full
  have good : (B.obj j).hom ⁻¹ᵁ O = ⊤ := by
    rw [← Scheme.Hom.comp_preimage] at stage
    change ((B.map v).left ≫ (B.obj i).hom) ⁻¹ᵁ O = ⊤ at stage
    rwa [Over.w] at stage
  refine ⟨j,?_⟩
  rintro _ ⟨y,rfl⟩
  let z := (pullbackSymmetry u (D.obj j).hom).hom y
  have hz : (B.obj j).hom z ∈ O := good.ge (show z ∈ (⊤ : (L.obj j).Opens) from trivial)
  have eq := congrArg (fun m ↦ m y) (pullbackSymmetry_hom_comp_snd u (D.obj j).hom)
  exact eq ▸ hz

include lim aff in
/-- Two sections on an affine étale chart that agree over the limit
already agree on the whole pullback of that chart to a later stage. -/
theorem etaleLimit_chartSections_eventually_equal (U : X.Etale) [IsAffine U.left]
    (a b : F.obj.obj (op U))
    (eq : chartSection c.pt.hom F (𝟙 ((etaleBaseChange c.pt.hom).obj U)) a =
      chartSection c.pt.hom F (𝟙 ((etaleBaseChange c.pt.hom).obj U)) b) :
    ∃ i : J, F.obj.map (pairedFirst U (D.obj i)).op a = F.obj.map (pairedFirst U (D.obj i)).op b := by
  let h := 𝟙 ((etaleBaseChange c.pt.hom).obj U)
  have hz : chartSection c.pt.hom F h (a-b) = 0 := by rw [map_sub,eq,sub_self]
  have ran := chartSection_range_vanishes c.pt.hom F h (a-b) hz
  change Set.range ((𝟙 _) ≫ pullback.fst U.hom c.pt.hom) ⊆ _ at ran
  rw [Category.id_comp] at ran
  obtain ⟨i,hi⟩ := etaleLimit_range_on_chart D c lim (U := U.left) U.hom (sectionVanishingOpen F U (a-b)) ran
  refine ⟨i,sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact section_map_zero_of_range_subset F (pairedFirst U (D.obj i)) (a-b) (fun y ↦ hi ⟨y,rfl⟩)

private def pairArrow {A P Q : X.Etale} (u : A ⟶ P) (v : A ⟶ Q) : A ⟶ pairedChart P Q :=
  MorphismProperty.Over.homMk (pullback.lift u.left v.left
    ((MorphismProperty.Over.w u).trans (MorphismProperty.Over.w v).symm))
    (by change _ ≫ pullback.snd P.hom Q.hom ≫ Q.hom = _; rw [pullback.lift_snd_assoc,MorphismProperty.Over.w])

omit [IsAffine X] in
private theorem pairArrow_first {A P Q : X.Etale} (u : A ⟶ P) (v : A ⟶ Q) :
    pairArrow u v ≫ pairedFirst P Q = u := MorphismProperty.Over.Hom.ext (pullback.lift_fst ..)

omit [IsAffine X] in
private theorem pairArrow_second {A P Q : X.Etale} (u : A ⟶ P) (v : A ⟶ Q) :
    pairArrow u v ≫ pairedSecond P Q = v := MorphismProperty.Over.Hom.ext (pullback.lift_snd ..)

include lim aff in
/-- A finite family covering the limit, whose two local sections agree
on each overlap after base change to the limit, glues on a common stage. -/
theorem etaleLimit_finiteSections_glue {n : ℕ} (U : Fin n → X.Etale) [∀ a, IsAffine (U a).left]
    (b : ∀ a, F.obj.obj (op (U a)))
    (cover : Set.range c.pt.hom ⊆ ⋃ a, Set.range (U a).hom)
    (agree : ∀ a b', let P := pairedChart (U a) (U b')
      let res := chartSection c.pt.hom F (𝟙 ((etaleBaseChange c.pt.hom).obj P))
      res (F.obj.map (pairedFirst (U a) (U b')).op (b a)) =
        res (F.obj.map (pairedSecond (U a) (U b')).op (b b'))) :
    ∃ (i : J) (z : F.obj.obj (op (D.obj i))), ∀ a,
      F.obj.map (pairedSecond (U a) (D.obj i)).op z =
        F.obj.map (pairedFirst (U a) (D.obj i)).op (b a) := by
  classical
  let O : X.Opens := ⟨⋃ a, Set.range (U a).hom, isOpen_iUnion fun a ↦ (U a).hom.isOpenMap.isOpen_range⟩
  have hc : Set.range (pullback.fst (𝟙 X) c.pt.hom) ⊆ (O : Set X) := by
    rintro _ ⟨y,rfl⟩
    apply cover
    refine ⟨pullback.snd (𝟙 X) c.pt.hom y,?_⟩
    exact congrArg (fun h : pullback (𝟙 X) c.pt.hom ⟶ X ↦ h y) (by simpa only [Category.comp_id] using (pullback.condition (f := 𝟙 X) (g := c.pt.hom)).symm)
  obtain ⟨i₀,cover₀⟩ := etaleLimit_range_on_chart D c lim (𝟙 X) O hc
  let P (t : Fin n × Fin n) := pairedChart (U t.1) (U t.2)
  let l (t : Fin n × Fin n) := F.obj.map (pairedFirst (U t.1) (U t.2)).op (b t.1)
  let r (t : Fin n × Fin n) := F.obj.map (pairedSecond (U t.1) (U t.2)).op (b t.2)
  have rel (t : Fin n × Fin n) := etaleLimit_chartSections_eventually_equal D c lim F (P t) (l t) (r t) (agree t.1 t.2)
  choose i h using rel
  let cone := IsCofiltered.cone (Discrete.functor (fun q : Option (Fin n × Fin n) ↦ q.elim i₀ i))
  let j := cone.pt
  let u₀ : j ⟶ i₀ := cone.π.app ⟨none⟩
  let u (t : Fin n × Fin n) : j ⟶ i t := cone.π.app ⟨some t⟩
  let N (a : Fin n) := pairedChart (U a) (D.obj j)
  let g (a : Fin n) := pairedSecond (U a) (D.obj j)
  let v (a : Fin n) := pairedFirst (U a) (D.obj j)
  have cov : Sieve.ofArrows N g ∈ X.smallEtaleTopology (D.obj j) := by
    apply (covering_iff _).mpr
    intro y
    have w : (D.obj j).hom y ∈ O := by
      apply cover₀
      let x := (D.map u₀).left y
      let e : (D.obj i₀).left ⟶ pullback (𝟙 X) (D.obj i₀).hom := pullback.lift (D.obj i₀).hom (𝟙 _) (by simp)
      refine ⟨e x,?_⟩
      have he : e ≫ pullback.fst (𝟙 X) (D.obj i₀).hom = (D.obj i₀).hom := pullback.lift_fst ..
      exact (congrArg (fun h : (D.obj i₀).left ⟶ X ↦ h x) he).trans
        (congrArg (fun h : (D.obj j).left ⟶ X ↦ h y) (MorphismProperty.Over.w (D.map u₀)))
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp w
    have : y ∈ Set.range (g a).left := by
      change y ∈ Set.range (pullback.snd (U a).hom (D.obj j).hom)
      rwa [Scheme.Pullback.range_snd]
    exact ⟨N a,g a,this.choose,Sieve.ofArrows_mk _ _ a,this.choose_spec⟩
  let FF := F.obj ⋙ forget (ModuleCat.{0} R)
  let b' (a : Fin n) := F.obj.map (v a).op (b a)
  have comp : Presieve.Arrows.Compatible FF g b' := by
    intro a d W f k _
    let t := (a,d)
    let w := pairArrow (f ≫ v a) (k ≫ v d)
    let w' := pairArrow w (f ≫ g a ≫ D.map (u t))
    have e := congrArg (F.obj.map w'.op) (h t)
    change F.obj.map f.op (F.obj.map (v a).op (b a)) = F.obj.map k.op (F.obj.map (v d).op (b d))
    have res {A B C : X.Etale} (m : A ⟶ B) (n : B ⟶ C) (z : F.obj.obj (op C)) :
        F.obj.map m.op (F.obj.map n.op z) = F.obj.map (m ≫ n).op z := (F.obj.map_comp_apply n.op m.op z).symm
    change F.obj.map w'.op (F.obj.map (pairedFirst (P t) (D.obj (i t))).op (F.obj.map (pairedFirst (U a) (U d)).op (b a))) =
      F.obj.map w'.op (F.obj.map (pairedFirst (P t) (D.obj (i t))).op (F.obj.map (pairedSecond (U a) (U d)).op (b d))) at e
    let fst := pairedFirst (P t) (D.obj (i t))
    have hfst : w' ≫ fst = w := pairArrow_first _ _
    have reduce {A : X.Etale} (p : P t ⟶ A) (b₀ : F.obj.obj (op A)) :
        F.obj.map w'.op (F.obj.map fst.op (F.obj.map p.op b₀)) = F.obj.map (w ≫ p).op b₀ := by
      rw [res w' fst,hfst,res w p]
    have ea := reduce (pairedFirst (U a) (U d)) (b a)
    have ed := reduce (pairedSecond (U a) (U d)) (b d)
    have w₁ : w ≫ pairedFirst (U a) (U d) = f ≫ v a := pairArrow_first _ _
    have w₂ : w ≫ pairedSecond (U a) (U d) = k ≫ v d := pairArrow_second _ _
    rw [w₁] at ea
    rw [w₂] at ed
    exact (res f (v a) _).trans (ea.symm.trans (e.trans (ed.trans (res k (v d) _).symm)))
  have sh := (isSheaf_iff_isSheaf_of_type X.smallEtaleTopology _).mp
    ((sheafCompose X.smallEtaleTopology (forget (ModuleCat.{0} R))).obj F).property
  obtain ⟨z,hz,_⟩ := (Presieve.isSheafFor_arrows_iff FF g).mp (sh.isSheafFor _ cov) b' comp
  exact ⟨j,z,hz⟩

end DimensionGrowth.EtaleField
