/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyCompletion
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusFactorization

/-! Extending deck transformations over the complete smooth curve from
the nonempty open which carries its finite étale cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- A map from a nonempty open of a normal curve to a proper variety extends
over the entire curve, keeping the given structure maps over the field. -/
theorem extendFromCurveOpen {k : Type} [Field k] {V Z T : Scheme.{0}}
    [IsIntegral V] (p : Z ⟶ Spec (.of k)) [IsCurve k p] [IsNormal Z]
    (q : T ⟶ Spec (.of k)) [IsProperVariety k q] (i : V ⟶ Z) [IsOpenImmersion i]
    (u : V ⟶ T) (overBase : u ≫ q = i ≫ p) :
    ∃ t : Z ⟶ T, t ≫ q = p ∧ i ≫ t = u := by
  let η := Z.fromSpecStalk (genericPoint Z)
  let z := IsLocalRing.closedPoint Z.functionField
  have hz : η z = genericPoint Z := Z.fromSpecStalk_closedPoint
  have hi : i (genericPoint V) = genericPoint Z := genericPoint_eq_of_isOpenImmersion i
  have range : Set.range η ⊆ Set.range i := by
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,hz]
    exact ⟨_,hi⟩
  let a := IsOpenImmersion.lift i η range
  have fac : a ≫ i = η := IsOpenImmersion.lift_fac ..
  have atGeneric : a z = genericPoint V := i.isOpenEmbedding.injective
    ((congrArg (fun f : Spec Z.functionField ⟶ Z ↦ f z) fac).trans (hz.trans hi.symm))
  have : IsDominant a := ⟨Dense.mono (s₁ := {genericPoint V})
    (Set.singleton_subset_iff.mpr ⟨z,atGeneric⟩) (dense_iff_closure_eq.mpr (genericPoint_spec V))⟩
  let source := Over.mk p
  let target := Over.mk q
  have : IsCurve k source.hom := inferInstanceAs (IsCurve k p)
  have : IsNormal source.left := inferInstanceAs (IsNormal Z)
  have : IsProperVariety k target.hom := inferInstanceAs (IsProperVariety k q)
  obtain ⟨t,ht,_⟩ := existsUnique_morphism_of_fromSpecStalk_genericPoint source target (a ≫ u)
    (by change (a ≫ u) ≫ q = η ≫ p; rw [Category.assoc,overBase,← Category.assoc,fac])
  have tw : t.left ≫ q = p := t.w
  refine ⟨t.left,tw,ext_of_isDominant_of_isSeparated q (by rw [Category.assoc,tw,overBase]) a ?_⟩
  exact (Category.assoc a i t.left).symm.trans ((congrArg (· ≫ t.left) fac).trans ht)

namespace RowCoverCompletion
variable {K : Type} [Field K] {D : Polynomial K} {V : Scheme.{0}} {h : V ⟶ parameterOpen D}
    {r : ℕ} (C : RowCoverCompletion h r)
attribute [local instance] finite curve smooth dominant
local instance deckLineProper : IsProper (lineBase K) := lineProper K

/-- Every deck automorphism of the open extends to an automorphism of the
complete curve over the same projective line. -/
theorem extendDeck [IsIntegral V] (e : V ≅ V) (he : e.hom ≫ h = h) :
    ∃ d : C.carrier ≅ C.carrier, C.inclusion ≫ d.hom = e.hom ≫ C.inclusion ∧
      d.hom ≫ C.projection = C.projection := by
  let i := C.inclusion
  let f := C.projection
  let p := f ≫ lineBase K
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) C.square.flip inferInstance
  have : IsProper p := inferInstanceAs (IsProper (C.projection ≫ lineBase K))
  have : IsProperVariety K p := (isProperVariety_iff_isProper K p).mpr ‹IsProper p›
  have : IsNormal C.carrier := isNormal_of_smooth_over_field p
  have : IsDominant i := i.isDominant_of_isOpenMap i.isOpenMap
  have extend (u : V ⟶ V) (hu : u ≫ h = h) :
      ∃ t : C.carrier ⟶ C.carrier, t ≫ f = f ∧ i ≫ t = u ≫ i := by
    have base : (u ≫ i) ≫ f = i ≫ f := by
      rw [Category.assoc, C.square.w, ← Category.assoc, hu]
    obtain ⟨t,ht,otu⟩ := extendFromCurveOpen p p i (u ≫ i) (by
      change (u ≫ i) ≫ f ≫ lineBase K = i ≫ f ≫ lineBase K
      rw [← Category.assoc (u ≫ i),base,Category.assoc])
    refine ⟨t,ext_of_isDominant_of_isSeparated (lineBase K) ((Category.assoc ..).trans ht) i ?_,otu⟩
    exact (Category.assoc i t f).symm.trans ((congrArg (· ≫ f) otu).trans base)
  obtain ⟨t,ht,it⟩ := extend e.hom he
  obtain ⟨s,hs,is'⟩ := extend e.inv ((Iso.inv_comp_eq e).mpr he.symm)
  refine ⟨⟨t,s,?_,?_⟩,it,ht⟩
  · apply ext_of_isDominant_of_isSeparated f (by rw [Category.assoc,hs,ht,Category.id_comp]) i
    rw [← Category.assoc,it,Category.assoc,is',e.hom_inv_id_assoc,Category.comp_id]
  · apply ext_of_isDominant_of_isSeparated f (by rw [Category.assoc,ht,hs,Category.id_comp]) i
    rw [← Category.assoc,is',Category.assoc,it,e.inv_hom_id_assoc,Category.comp_id]

end RowCoverCompletion
end DimensionGrowth.Katz
