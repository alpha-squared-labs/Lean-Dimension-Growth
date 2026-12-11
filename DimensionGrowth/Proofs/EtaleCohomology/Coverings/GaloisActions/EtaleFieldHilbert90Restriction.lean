/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverOrdinaryShapiro

/-! Hilbert 90 on an étale field neighbourhood. Localizing the small site
at the neighbourhood preserves the presentation and restricts the unit
sheaf to the actual unit sheaf of the extension field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On an étale slice the sections and restriction maps of the unit
sheaf are the units and pullback maps of the very same test schemes. -/
def etaleNeighbourhoodUnitsIso {Y : Scheme.{0}} (V : Y.Etale) :
    (schemeCoverRestriction V).obj (etaleUnits Y) ≅ etaleUnits V.left :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Evaluation on any étale spectrum of a field preserves surjectivity
for a sheaf quotient with kernel the units. -/
theorem unitsKernel_etaleField_surjective (K L : Type) [Field K] [Field L]
    (v : Spec (.of L) ⟶ Spec (.of K)) [Etale v]
    {E Q : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{0}}
    (i : etaleUnits (Spec (.of K)) ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0)
    (ex : (ShortComplex.mk i π w).ShortExact) :
    Function.Surjective (π.hom.app (op (Scheme.Etale.mk v))) := by
  let V := Scheme.Etale.mk v
  let R : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{0} ⥤
      Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{0} := schemeCoverRestriction V
  have : PreservesLimitsOfSize.{0,0} (sliceSheafEquiv AddCommGrpCat.{0} V).functor :=
    (sliceSheafEquiv AddCommGrpCat.{0} V).symm.toAdjunction.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits R := inferInstanceAs (PreservesFiniteLimits
    ((Spec (.of K)).smallEtaleTopology.overPullback AddCommGrpCat.{0} V ⋙ (sliceSheafEquiv AddCommGrpCat.{0} V).functor))
  have := (schemeCoverAdjunction V).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits R := inferInstanceAs (PreservesFiniteColimits (schemeCoverRestriction V))
  have : R.Additive := ⟨rfl⟩
  have : R.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let D : ShortComplex (Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{0}) :=
    (ShortComplex.mk i π w).map R
  let c := etaleNeighbourhoodUnitsIso V
  let d : etaleUnits (Spec (.of L)) ⟶ D.X₂ := c.inv ≫ D.f
  have wd : d ≫ D.g = 0 := by simp only [d, Category.assoc, D.zero, comp_zero]
  let D' := ShortComplex.mk d D.g wd
  let same : D' ≅ D := ShortComplex.isoMk c.symm (Iso.refl _) (Iso.refl _)
    (Category.comp_id _).symm ((Category.id_comp _).trans (Category.comp_id _).symm)
  have onto := unitsKernel_section_surjective L d D.g wd
    (ShortComplex.shortExact_of_iso same.symm (ex.map_of_exact R))
  let U := (ArtinSchreierTwist.sliceEquiv V).inverse.obj (baseObject (Spec (.of L)))
  let e : U.left ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  intro y
  obtain ⟨x,hx⟩ := onto (Q.obj.map e.hom.op y)
  refine ⟨E.obj.map e.inv.op x, (π.hom.naturality_apply e.inv.op x).trans ?_⟩
  refine (congrArg (Q.obj.map e.inv.op) hx).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id, Functor.map_id_apply]

end DimensionGrowth.EtaleField
