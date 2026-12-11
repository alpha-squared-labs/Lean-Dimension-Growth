/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictChartDescent

/-! Lifting actual inverse-image sections from finitely many affine étale charts
to one stage in the strict localization argument of Stacks 03Q9. -/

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
local notation "s" => c.pt.hom
local notation "S" => c.pt.left
local notation "G" => (arithmeticPullback (s) (ModuleCat.{0} R)).obj F
local notation "B" => etaleBaseChange (s)
local notation "H" => kanStages D c (s) (baseObject (S)) (etaleLimitTerminalPresentation D c)

section Relative
variable (G₀ : Sheaf c.pt.left.smallEtaleTopology (ModuleCat.{0} R))
    (μ : F ⟶ ((etaleBaseChange c.pt.hom).sheafPushforwardContinuous (ModuleCat.{0} R) _ _).obj G₀)

include lim aff in
/-- A morphism detecting vanishing on the limit lifts a section once it has local preimages on a finite family of original affine charts covering the limit. -/
theorem etaleLimit_lift_along_map {n : ℕ} (U : Fin n → X.Etale) [∀ a, IsAffine (U a).left]
    (z : G₀.obj.obj (op (baseObject (S)))) (b : ∀ a, F.obj.obj (op (U a)))
    (cover : Set.range (s) ⊆ ⋃ a, Set.range (U a).hom)
    (loc : ∀ a, μ.hom.app (op (U a)) (b a) = G₀.obj.map (toBase ((B).obj (U a))).op z)
    (detect : ∀ (N : X.Etale) (a : F.obj.obj (op N)), μ.hom.app (op N) a = 0 →
      chartSection (s) F (𝟙 ((B).obj N)) a = 0) :
    ∃ (i : J) (v : F.obj.obj (op (D.obj i))),
      G₀.obj.map ((H).obj (op i)).hom (μ.hom.app (op (D.obj i)) v) = z := by
  have nat {A W : X.Etale} (f : A ⟶ W) (a : F.obj.obj (op W)) :
      μ.hom.app _ (F.obj.map f.op a) = G₀.obj.map ((B).map f).op (μ.hom.app _ a) :=
    μ.hom.naturality_apply f.op a
  have resBase {A B₀ : (S).Etale} (f : A ⟶ B₀) : G₀.obj.map f.op (G₀.obj.map (toBase B₀).op z) =
      G₀.obj.map (toBase A).op z := (G₀.obj.map_comp_apply (toBase B₀).op f.op z).symm.trans
        (congrArg (fun k : A ⟶ baseObject (S) ↦ G₀.obj.map k.op z) (eq_toBase (f ≫ toBase B₀)))
  have agree (a d : Fin n) : let P := pairedChart (U a) (U d)
      let res := chartSection (s) F (𝟙 ((B).obj P))
      res (F.obj.map (pairedFirst (U a) (U d)).op (b a)) =
        res (F.obj.map (pairedSecond (U a) (U d)).op (b d)) := by
    dsimp only
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply detect
    rw [map_sub,sub_eq_zero,nat,nat,loc,loc,resBase,resBase]
  obtain ⟨i,v,glue⟩ := etaleLimit_finiteSections_glue D c lim F U b cover agree
  let k := ((H).obj (op i)).hom.unop
  refine ⟨i,v,?_⟩
  let W (a : Fin n) := (B).obj (U a)
  let leg (a : Fin n) := toBase (W a)
  have cov : Sieve.ofArrows W leg ∈ (S).smallEtaleTopology (baseObject (S)) := by
    apply (covering_iff _).mpr
    intro y
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (cover ⟨y,rfl⟩)
    have hy : y ∈ Set.range (leg a).left := by
      change y ∈ Set.range (pullback.snd (U a).hom (s))
      rwa [Scheme.Pullback.range_snd]
    exact ⟨W a,leg a,hy.choose,Sieve.ofArrows_mk _ _ a,hy.choose_spec⟩
  have sh := (isSheaf_iff_isSheaf_of_type (S).smallEtaleTopology _).mp
    ((sheafCompose (S).smallEtaleTopology (forget (ModuleCat.{0} R))).obj G₀).property
  apply (sh.isSheafFor _ cov).isSeparatedFor.ext
  intro Y f hf
  cases hf with
  | mk a =>
    let t := pairChartLift (s) (𝟙 (W a)) (leg a ≫ k)
    let l := pairedFirst (U a) (D.obj i)
    let r := pairedSecond (U a) (D.obj i)
    have tr : t ≫ (B).map r = leg a ≫ k := pairChartLift_second _ _ _
    have tl : t ≫ (B).map l = 𝟙 (W a) := pairChartLift_first _ _ _
    have e := congrArg (fun x ↦ G₀.obj.map t.op (μ.hom.app _ x)) (glue a)
    change G₀.obj.map t.op (μ.hom.app _ (F.obj.map r.op v)) =
      G₀.obj.map t.op (μ.hom.app _ (F.obj.map l.op (b a))) at e
    have e' := (congrArg (G₀.obj.map t.op) (nat r v)).symm.trans (e.trans (congrArg (G₀.obj.map t.op) (nat l (b a))))
    have res {A B₁ C : (S).Etale} (f : A ⟶ B₁) (g : B₁ ⟶ C) (x : G₀.obj.obj (op C)) :
        G₀.obj.map f.op (G₀.obj.map g.op x) = G₀.obj.map (f ≫ g).op x := (G₀.obj.map_comp_apply g.op f.op x).symm
    have er := (res t ((B).map r) (μ.hom.app _ v)).trans (congrArg (fun m ↦ G₀.obj.map m.op (μ.hom.app _ v)) tr)
    have el := (res t ((B).map l) (μ.hom.app _ (b a))).trans (congrArg (fun m ↦ G₀.obj.map m.op (μ.hom.app _ (b a))) tl)
    have eid : G₀.obj.map (𝟙 (W a)).op (μ.hom.app _ (b a)) = μ.hom.app _ (b a) := by simp
    exact (res (leg a) k _).trans (er.symm.trans (e'.trans (el.trans (eid.trans (loc a)))))
end Relative

include lim aff in
/-- A global section on the limit, represented by sections on fixed charts
covering the limit, is the restriction of one section at a finite stage. -/
theorem etaleLimit_section_from_fixed_charts {n : ℕ} (U : Fin n → X.Etale) [∀ a, IsAffine (U a).left]
    (z : (G).obj.obj (op (baseObject (S)))) (b : ∀ a, F.obj.obj (op (U a)))
    (cover : Set.range (s) ⊆ ⋃ a, Set.range (U a).hom)
    (loc : ∀ a, chartSection (s) F (𝟙 ((B).obj (U a))) (b a) =
      (G).obj.map (toBase ((B).obj (U a))).op z) :
    ∃ (i : J) (v : F.obj.obj (op (D.obj i))), chartSection (s) F ((H).obj (op i)).hom.unop v = z := by
  let μ := ((etaleBaseChange (s)).sheafAdjunctionContinuous (ModuleCat.{0} R) X.smallEtaleTopology (S).smallEtaleTopology).unit.app F
  have eid (N : X.Etale) (a : F.obj.obj (op N)) :
      chartSection (s) F (𝟙 ((B).obj N)) a = μ.hom.app (op N) a := by
    simp [chartSection,μ]
    rfl
  obtain ⟨i,v,h⟩ := etaleLimit_lift_along_map D c lim F (G) μ U z b cover
    (fun a ↦ (eid _ _).symm.trans (loc a)) (fun N a h ↦ (eid N a).trans h)
  exact ⟨i,v,h⟩
end DimensionGrowth.EtaleField
