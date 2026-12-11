/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.LimitCohomologyQcqsRestriction
import Mathlib.CategoryTheory.Presentable.Directed

/-! Detection of étale cohomology classes on the scheme-theoretic strict
localization of a qcqs morphism. Stacks 09YQ applies after reindexing the
pointed affine charts by a directed set. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleBaseChange
open Stacks.EtaleCohomology Stacks.EtaleCohomology.LimitExt
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Injectivity in the continuity theorem on a small cofiltered category.
Only stages have to be qcqs; the limit can be non-Noetherian. -/
theorem qcqs_limit_restriction_zero_iff {J : Type} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ Scheme.{0}) [∀ {i j} (v : i ⟶ j), IsAffineHom (D.map v)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) (i : J)
    (F : Sheaf (D.obj i).smallEtaleTopology AddCommGrpCat.{1}) (q : ℕ) (x : Sheaf.H.{1} F q) :
    etaleCohomologyRestrictionMap.{0,0,1} (c.π.app i) F q x = 0 ↔
      ∃ (j : J) (v : j ⟶ i), etaleCohomologyRestrictionMap.{0,0,1} (D.map v) F q x = 0 := by
  constructor
  · intro hx
    obtain ⟨P,_,_,_,G,_⟩ := IsFiltered.exists_directed Jᵒᵖ
    let a : StructuredArrow (op i) G := Classical.arbitrary _
    let v : G.leftOp.obj (op a.right) ⟶ i := a.hom.unop
    let E := G.leftOp ⋙ D
    let c' := c.whisker G.leftOp
    have hc' := (Functor.Initial.isLimitWhiskerEquiv G.leftOp c).symm hc
    have {p p' : Pᵒᵖ} (w : p ⟶ p') : IsAffineHom (E.map w) := inferInstanceAs (IsAffineHom (D.map (G.leftOp.map w)))
    have : CompactSpace (E.obj (op a.right)) := inferInstanceAs (CompactSpace (D.obj _))
    have : QuasiSeparatedSpace (E.obj (op a.right)) := inferInstanceAs (QuasiSeparatedSpace (D.obj _))
    have zero := (restriction_restriction_eq_zero_iff (D.map v) (c'.π.app (op a.right))
      (c.π.app i) (c.w v).symm F q x).mpr hx
    obtain ⟨p,hp,eq⟩ := exists_le_restriction_eq_zero_of_qcqs E c' hc' a.right _ q _ zero
    let w := G.leftOp.map (homOfLE hp).op
    exact ⟨_,w ≫ v,(restriction_restriction_eq_zero_iff (D.map v) (D.map w)
      (D.map (w ≫ v)) (D.map_comp w v) F q x).mp eq⟩
  · rintro ⟨j,v,hv⟩
    apply (restriction_restriction_eq_zero_iff (D.map v) (c.π.app j) (c.π.app i) (c.w v).symm F q x).mp
    rw [hv, map_zero]

/-- Vanishing on the limit is equivalent to eventual vanishing of each
class on each refinement of the original stage. The coefficient isomorphism
allows the inverse images in successive restrictions to be associated freely. -/
theorem qcqs_limit_cohomology_zero_iff {J : Type} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ Scheme.{0}) [∀ {i j} (v : i ⟶ j), IsAffineHom (D.map v)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (c : Cone D) (hc : IsLimit c) (i : J)
    (F : Sheaf (D.obj i).smallEtaleTopology AddCommGrpCat.{1}) (q : ℕ) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (c.π.app i)).obj F) q) ↔
      ∀ (j : J) (v : j ⟶ i) (G : Sheaf (D.obj j).smallEtaleTopology AddCommGrpCat.{1})
        (_ : G ≅ (etaleAbelianInverseImage.{0,0} (D.map v)).obj F) (y : Sheaf.H.{1} G q),
        ∃ (k : J) (w : k ⟶ j), etaleCohomologyRestrictionMap.{0,0,1} (D.map w) G q y = 0 := by
  constructor
  · intro hz j v G e y
    let u := (etaleAbelianInverseImage.{0,0} (c.π.app j)).mapIso e ≪≫
      ((etaleAbelianInverseImageCompIso'.{0,0} (c.π.app j) (D.map v) (c.π.app i) (c.w v).symm).app F).symm
    apply (qcqs_limit_restriction_zero_iff D c hc j G q y).mp
    exact (Stacks.ExtTransport.comp_mk₀_eq_zero_iff u _).mp (hz.elim _ _)
  · intro kill
    obtain ⟨P,_,_,_,G,_⟩ := IsFiltered.exists_directed Jᵒᵖ
    let a : StructuredArrow (op i) G := Classical.arbitrary _
    let v : G.leftOp.obj (op a.right) ⟶ i := a.hom.unop
    let E := G.leftOp ⋙ D
    let c' := c.whisker G.leftOp
    have hc' := (Functor.Initial.isLimitWhiskerEquiv G.leftOp c).symm hc
    have {p p' : Pᵒᵖ} (w : p ⟶ p') : IsAffineHom (E.map w) := inferInstanceAs (IsAffineHom (D.map (G.leftOp.map w)))
    have : CompactSpace (E.obj (op a.right)) := inferInstanceAs (CompactSpace (D.obj _))
    have : QuasiSeparatedSpace (E.obj (op a.right)) := inferInstanceAs (QuasiSeparatedSpace (D.obj _))
    let F₀ := (etaleAbelianInverseImage.{0,0} (D.map v)).obj F
    let e := (etaleAbelianInverseImageCompIso'.{0,0} (c'.π.app (op a.right))
      (D.map v) (c.π.app i) (c.w v).symm).app F
    have van (x : Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (c'.π.app (op a.right))).obj F₀) q) : x = 0 := by
      obtain ⟨p,hp,y,hy⟩ := exists_le_restriction_eq_of_qcqs E c' hc' a.right F₀ q x
      let w := G.leftOp.map (homOfLE hp).op
      let F' := (etaleAbelianInverseImage.{0,0} (D.map w)).obj F₀
      let u := (etaleAbelianInverseImageCompIso'.{0,0} (D.map w) (D.map v)
        (D.map (w ≫ v)) (D.map_comp w v)).app F
      have z := (qcqs_limit_restriction_zero_iff D c hc _ F' q y).mpr (kill _ (w ≫ v) F' u.symm y)
      change etaleCohomologyRestrictionMap.{0,0,1} (c'.π.app (op p)) _ q y = 0 at z
      rw [z] at hy
      simpa using hy.symm
    have zero (x : Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (c.π.app i)).obj F) q) : x = 0 :=
      (Stacks.ExtTransport.comp_mk₀_eq_zero_iff e x).mp (van _)
    exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

variable {S X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (f : X ⟶ S)

instance strictFibreStage_compact [QuasiCompact f] (j : smallPointedChart s) :
    CompactSpace ((strictFibreDiagram s f).obj j) := by
  have : IsAffine ((chartOverDiagram s).obj j).left := inferInstanceAs (IsAffine ((chartSchemes s).obj j))
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst ((chartOverDiagram s).obj j).hom f)

instance strictFibreStage_quasiSeparated [QuasiSeparated f] (j : smallPointedChart s) :
    QuasiSeparatedSpace ((strictFibreDiagram s f).obj j) := by
  have : IsAffine ((chartOverDiagram s).obj j).left := inferInstanceAs (IsAffine ((chartSchemes s).obj j))
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst ((chartOverDiagram s).obj j).hom f)

variable [QuasiCompact f] [QuasiSeparated f] (i : smallPointedChart s)
    (F : Sheaf ((strictFibreDiagram s f).obj i).smallEtaleTopology AddCommGrpCat.{1}) (q : ℕ)

/-- For a qcqs map, a class on the inverse image of a pointed affine
neighbourhood vanishes on the strict localization precisely when some
pointed affine refinement kills it. -/
theorem strictFibre_restriction_zero_iff (x : Sheaf.H.{1} F q) :
    etaleCohomologyRestrictionMap.{0,0,1} ((strictFibreCone s f).π.app i) F q x = 0 ↔
      ∃ (j : smallPointedChart s) (v : j ⟶ i),
        etaleCohomologyRestrictionMap.{0,0,1} ((strictFibreDiagram s f).map v) F q x = 0 :=
  qcqs_limit_restriction_zero_iff _ (strictFibreCone s f) (strictFibreIsLimit s f) i F q x

/-- The cohomology on the scheme over the strict localization vanishes
exactly when every class on a pointed refinement dies on a further refinement. -/
theorem strictFibre_cohomology_zero_iff :
    let D := strictFibreDiagram s f
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} ((strictFibreCone s f).π.app i)).obj F) q) ↔
      ∀ (j : smallPointedChart s) (v : j ⟶ i) (G : Sheaf (D.obj j).smallEtaleTopology AddCommGrpCat.{1})
        (_ : G ≅ (etaleAbelianInverseImage.{0,0} (D.map v)).obj F) (y : Sheaf.H.{1} G q),
        ∃ (k : smallPointedChart s) (w : k ⟶ j), etaleCohomologyRestrictionMap.{0,0,1} (D.map w) G q y = 0 :=
  qcqs_limit_cohomology_zero_iff _ (strictFibreCone s f) (strictFibreIsLimit s f) i F q

end DimensionGrowth.EtaleBaseChange
