/-
The valuative extension proof follows Tau Ceti contributors, Birational/RationalMap/ValuationRing,
revision 76161b5b, copyright 2026, licensed under Apache 2.0.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierSmoothCurveOrder
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveSectionSupport

/-! Extension of a map from the function field on a smooth curve to a
proper scheme. The local maps from the valuative criterion spread out and
agree on overlaps by separatedness. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

variable {X Y S : Scheme.{0}}

@[reassoc]
theorem openStalk_generization (U : X.Opens) {x z : X} (h : z ⤳ x) (hx : x ∈ U) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem z (h.mem_open U.is_open' hx) := by
  rw [← cancel_mono U.ι]
  simp [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem partialMap_genericStalk [IrreducibleSpace X] (g : X.PartialMap Y) {x : X}
    (hx : x ∈ g.domain) : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      g.fromSpecStalkOfMem hx = g.fromFunctionField := by
  simp only [PartialMap.fromSpecStalkOfMem,openStalk_generization_assoc]

/-- Extend an actual morphism from the generic point over S across every
point of an integral scheme with valuation rings as its ordinary local rings. -/
theorem extendGenericMap_toProper [IsIntegral X] (f : X ⟶ S) (g : Y ⟶ S) [IsProper g]
    (val : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (φ : Spec X.functionField ⟶ Y)
    (over : φ ≫ g = X.fromSpecStalk (genericPoint X) ≫ f) :
    ∃ h : X ⟶ Y, h ≫ g = f ∧ X.fromSpecStalk (genericPoint X) ≫ h = φ := by
  let sq (x : X) : ValuativeCommSq g :=
    { R := X.presheaf.stalk x
      K := X.functionField
      valuationRing := val x
      i₁ := φ
      i₂ := X.fromSpecStalk x ≫ f
      commSq := ⟨by
        rw [over,← Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc
          ((genericPoint_spec X).specializes (Set.mem_univ x))]
        rfl⟩ }
  let lift (x : X) := ((UniversallyClosed.eq_valuativeCriterion.le _ _ g inferInstance).1 (sq x)).exists_lift.some
  let ext (x : X) := PartialMap.ofFromSpecStalk f g (lift x).l (lift x).fac_right
  have mem (x : X) : x ∈ (ext x).domain := PartialMap.mem_domain_ofFromSpecStalk .. 
  have compat (x : X) : (ext x).hom ≫ g = (ext x).domain.ι ≫ f := PartialMap.ofFromSpecStalk_comp ..
  have generic (x : X) (hη : genericPoint X ∈ (ext x).domain) :
      (ext x).fromSpecStalkOfMem hη = φ := by
    refine Eq.trans ?_ (lift x).fac_left
    rw [← PartialMap.fromSpecStalkOfMem_ofFromSpecStalk f g _ (lift x).fac_right]
    exact (partialMap_genericStalk (ext x) (mem x)).symm
  have cover : IsOpenCover (fun x ↦ (ext x).domain) :=
    eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x,mem x⟩
  let c := X.openCoverOfIsOpenCover _ cover
  have agree (x z : X) : pullback.fst (ext x).domain.ι (ext z).domain.ι ≫ (ext x).hom =
      pullback.snd _ _ ≫ (ext z).hom := by
    have hx := (genericPoint_specializes x).mem_open (ext x).domain.is_open' (mem x)
    have hz := (genericPoint_specializes z).mem_open (ext z).domain.is_open' (mem z)
    have : (ext x).IsOver f g := ⟨compat x⟩
    have : (ext z).IsOver f g := ⟨compat z⟩
    have H := (PartialMap.equiv_iff_of_isSeparated f g).mp
      (PartialMap.equiv_of_fromSpecStalkOfMem_eq (ext x) (ext z) hx hz
        ((generic x hx).trans (generic z hz).symm))
    rw [← cancel_epi (isPullback_opens_inf (ext x).domain (ext z).domain).isoPullback.hom,
      IsPullback.isoPullback_hom_fst_assoc,IsPullback.isoPullback_hom_snd_assoc]
    exact H
  let h := c.glueMorphisms (fun x ↦ (ext x).hom) agree
  have restrict (x : X) : (ext x).domain.ι ≫ h = (ext x).hom := Cover.ι_glueMorphisms c _ _ x
  refine ⟨h,c.hom_ext _ _ (fun x ↦ ?_),?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (restrict x)).trans (compat x))
  · let η := genericPoint X
    rw [← Opens.fromSpecStalkOfMem_ι _ _ (mem η),Category.assoc,restrict]
    exact generic η (mem η)

/-- On an integral smooth curve of relative dimension one all ordinary
local rings satisfy the valuative extension hypothesis, including the generic point. -/
theorem smoothCurve_extendGenericMap {k : Type} [Field k] [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim X ≤ 1)
    (g : Y ⟶ Spec (.of k)) [IsProper g] (φ : Spec X.functionField ⟶ Y)
    (over : φ ≫ g = X.fromSpecStalk (genericPoint X) ≫ f) :
    ∃ h : X ⟶ Y, h ≫ g = f ∧ X.fromSpecStalk (genericPoint X) ≫ h = φ := by
  apply extendGenericMap_toProper f g _ φ over
  intro x
  by_cases eq : x = genericPoint X
  · subst x
    exact inferInstanceAs (ValuationRing X.functionField)
  · have := smoothCartier_closedPointDVR f x (curve_closedPoint_of_ne_generic dim eq)
    infer_instance

end DimensionGrowth.EtaleCompactSections
