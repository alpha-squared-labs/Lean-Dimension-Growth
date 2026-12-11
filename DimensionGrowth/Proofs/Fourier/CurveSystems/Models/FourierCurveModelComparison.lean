/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveFiniteGenericMap
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology

/-! Finite comparison with an arbitrary proper model of the same affine chart.
The cartesian square over the chart also covers singular target curves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

variable {U X Y : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]

/-- A separated morphism agreeing with the two inclusions of a dense open
has exactly that open as its inverse image, scheme-theoretically. -/
theorem sharedOpen_isPullback [IsDominant i] (h : X ⟶ Y) [IsSeparated h] (w : i ≫ h = j) :
    IsPullback (𝟙 U) i j h := by
  let l := pullback.lift (𝟙 U) i (by simpa using w.symm : (𝟙 U) ≫ j = i ≫ h)
  have fst : l ≫ pullback.fst j h = 𝟙 U := pullback.lift_fst ..
  have snd : l ≫ pullback.snd j h = i := pullback.lift_snd ..
  have : IsClosedImmersion (l ≫ pullback.fst j h) := fst ▸ inferInstanceAs (IsClosedImmersion (𝟙 U))
  have : IsClosedImmersion l := IsClosedImmersion.of_comp l (pullback.fst j h)
  have : IsDominant (l ≫ pullback.snd j h) := snd ▸ inferInstanceAs (IsDominant i)
  have : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l (pullback.snd j h)
  have : Surjective l := surjective_of_isDominant_of_isClosed_range l l.isClosedEmbedding.isClosed_range
  have : IsOpenImmersion (l ≫ pullback.snd j h) := snd ▸ inferInstanceAs (IsOpenImmersion i)
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l (pullback.snd j h)
  have : IsIso l := isIso_of_isOpenImmersion_of_opensRange_eq_top l
    (TopologicalSpace.Opens.ext (Set.range_eq_univ.mpr l.surjective))
  exact IsPullback.of_iso_pullback ⟨by simpa using w.symm⟩ (asIso l) fst snd

variable {k : Type} [Field k] [IsIntegral U] [CompactSpace U] [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (dim : topologicalKrullDim X = 1) (g : Y ⟶ Spec (.of k)) [IsProper g]

include dim in
/-- The common chart extends to a finite comparison from a smooth proper
curve to any proper target containing that chart over the ground field. -/
theorem smoothProperCurve_sharedOpen (over : i ≫ f = j ≫ g) :
    ∃ h : X ⟶ Y, IsFinite h ∧ h ≫ g = f ∧ IsPullback (𝟙 U) i j h := by
  let ηU := U.fromSpecStalk (genericPoint U)
  let ηX := X.fromSpecStalk (genericPoint X)
  let e := asIso (Spec.map i.functionFieldMap)
  have eq : e.hom ≫ ηX = ηU ≫ i := i.SpecMap_functionFieldMap_fromSpecStalk
  let φ := e.inv ≫ ηU ≫ j
  have base : φ ≫ g = ηX ≫ f := by
    dsimp only [φ]
    rw [Category.assoc,Category.assoc,← over,← Category.assoc ηU,← eq,Category.assoc,Iso.inv_hom_id_assoc]
  obtain ⟨h,fac,gen⟩ := smoothCurve_extendGenericMap f dim.le g φ base
  have : IsDominant ηU := by
    constructor
    rw [denseRange_iff_closure_range,← Set.univ_subset_iff,← (genericPoint_spec U).def]
    apply closure_mono
    exact Set.singleton_subset_iff.mpr ⟨_,Scheme.fromSpecStalk_closedPoint⟩
  have onOpen : i ≫ h = j := by
    apply ext_of_isDominant_of_isSeparated g (by rw [Category.assoc,fac,over]) ηU
    rw [← Category.assoc,← eq,Category.assoc,gen]
    simp [φ]
  have : IsProper (h ≫ g) := fac ▸ inferInstanceAs (IsProper f)
  have : IsProper h := IsProper.of_comp h g
  have fin : IsFinite h := by
    apply properCurveMap_finite dim h
    intro closed
    have pt : h (genericPoint X) = j (genericPoint U) := by
      rw [← genericPoint_eq_of_isOpenImmersion i]
      exact congrArg (fun t : U ⟶ Y ↦ t (genericPoint U)) onOpen
    rw [pt] at closed
    have singleton : j ⁻¹' ({j (genericPoint U)} : Set Y) = {genericPoint U} :=
      by ext z; exact j.isOpenEmbedding.injective.eq_iff
    have cl := singleton ▸ closed.preimage j.continuous
    exact closedPoint_ne_curveGeneric ⟨genericPoint U,cl⟩ (openCurve_dimension f dim i) rfl
  exact ⟨h,fin,fac,sharedOpen_isPullback i j h onOpen⟩

end DimensionGrowth.EtaleCompactSections
