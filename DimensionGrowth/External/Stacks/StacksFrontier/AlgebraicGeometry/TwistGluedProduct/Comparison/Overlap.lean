/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.TwistGluedProduct.Comparison.Chart

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ChartTransNonNested
open Stacks.AlgebraicGeometry.ChartTransRelativeProj
open Stacks.AlgebraicGeometry.NestedCocycleReduction
open Stacks.AlgebraicGeometry.NestedCocycleTail
open Stacks.AlgebraicGeometry.ProjInclusionTwist
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistCocycle
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.ProjTwistCompTwistMap
open Stacks.AlgebraicGeometry.PullbackUnit
open Stacks.AlgebraicGeometry.PushforwardCocycle
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists

namespace Stacks.AlgebraicGeometry.TwistGluedProduct

attribute [local implicit_reducible] AlgebraicGeometry.Proj

universe u w

/-! ### The pushed-forward comparison of a base-nested pair -/

section Nested

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- **The pushed-forward comparison of a base-nested pair respects the canonical product**, on the
sections over every open of the relative projective spectrum inside the inverse image of the
smaller affine open. -/
public theorem cmpNested_mul (i j : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (cmpNested A W U h hW hU (i + j)).app V hV
        (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
          ((cmpNested A W U h hW hU i).app V hV a)
          ((cmpNested A W U h hW hU j).app V hV b) := by
  refine Eq.trans (cmpNested_app_val A W U h hW hU (i + j) V hV _) ?_
  refine Eq.trans (chartLeg_mul A W U h hW hU i j (chart_preimage_eq A W U h hW hU V)
    (homOfLE (image_preimage_le_preimage A W U h hW hU V)) a b) ?_
  exact congrArg₂ (absoluteTwistProduct (A.grading W) i j
      ((relativeProj A).chart W hW ⁻¹ᵁ V))
    (cmpNested_app_val A W U h hW hU i V hV a).symm
    (cmpNested_app_val A W U h hW hU j V hV b).symm

/-- **The pushed-forward comparison of a base-nested pair carries the unit section to the unit
section.** -/
public theorem cmpNested_one (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    (cmpNested A W U h hW hU 0).app V hV
        (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V) :=
  (cmpNested_app_val A W U h hW hU 0 V hV _).trans
    (chartLeg_one A W U h hW hU (chart_preimage_eq A W U h hW hU V)
      (homOfLE (image_preimage_le_preimage A W U h hW hU V)))

end Nested

/-! ### The comparison through a third chart -/

section Meet

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (hW : IsAffineOpen W)
  (hU : IsAffineOpen U)

/-- **The comparison through a third chart respects the canonical product.** `meetLoc` is the
comparison with the member's own chart followed by the inverse of the other one, and the member's
comparison with the smaller chart is injective, so this is `isMul_of_model` at `cmpNested_mul`
for the two nested pairs `m ⊆ U` and `m ⊆ W`. -/
public theorem meetLoc_mul (i j : ℤ) (m : meetIndex W U)
    (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.val.val : S.Opens))
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (meetLoc A W U hW hU (i + j) m).app V hV
        (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
          ((meetLoc A W U hW hU i m).app V hV a)
          ((meetLoc A W U hW hU j m).app V hV b) :=
  isMul_of_model hV
    (meetLoc A W U hW hU i m) (meetLoc A W U hW hU j m) (meetLoc A W U hW hU (i + j) m)
    (cmpNested A (m.val.val : S.Opens) W (m.property.trans inf_le_left) m.val.property hW i)
    (cmpNested A (m.val.val : S.Opens) W (m.property.trans inf_le_left) m.val.property hW j)
    (cmpNested A (m.val.val : S.Opens) W (m.property.trans inf_le_left) m.val.property hW (i + j))
    (cmpNested A (m.val.val : S.Opens) U (m.property.trans inf_le_right) m.val.property hU i)
    (cmpNested A (m.val.val : S.Opens) U (m.property.trans inf_le_right) m.val.property hU j)
    (cmpNested A (m.val.val : S.Opens) U (m.property.trans inf_le_right) m.val.property hU (i + j))
    (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V))
    (absoluteTwistProduct (A.grading (m.val.val : S.Opens)) i j
      ((relativeProj A).chart (m.val.val : S.Opens) m.val.property ⁻¹ᵁ V))
    (isComposite_meetLoc A W U hW hU i m (m.property.trans inf_le_left)
        (m.property.trans inf_le_right) V hV)
    (isComposite_meetLoc A W U hW hU j m (m.property.trans inf_le_left)
        (m.property.trans inf_le_right) V hV)
    (isComposite_meetLoc A W U hW hU (i + j) m (m.property.trans inf_le_left)
      (m.property.trans inf_le_right) V hV)
    (cmpNested_mul A (m.val.val : S.Opens) U (m.property.trans inf_le_right) m.val.property hU
        i j V hV)
    (cmpNested_mul A (m.val.val : S.Opens) W (m.property.trans inf_le_left) m.val.property hW i j
        V hV) a b

/-- **The comparison through a third chart carries the unit section to the unit section.** -/
public theorem meetLoc_one (m : meetIndex W U) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ (m.val.val : S.Opens)) :
    (meetLoc A W U hW hU 0 m).app V hV
        (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V) :=
  isOne_of_model hV (meetLoc A W U hW hU 0 m)
    (cmpNested A (m.val.val : S.Opens) W (m.property.trans inf_le_left) m.val.property hW 0)
    (cmpNested A (m.val.val : S.Opens) U (m.property.trans inf_le_right) m.val.property hU 0)
    (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V))
    (absoluteTwistUnit (A.grading (m.val.val : S.Opens))
      ((relativeProj A).chart (m.val.val : S.Opens) m.val.property ⁻¹ᵁ V))
    (isComposite_meetLoc A W U hW hU 0 m (m.property.trans inf_le_left)
        (m.property.trans inf_le_right) V hV)
    (cmpNested_one A (m.val.val : S.Opens) U (m.property.trans inf_le_right) m.val.property hU V hV)
    (cmpNested_one A (m.val.val : S.Opens) W (m.property.trans inf_le_left) m.val.property hW V hV)

end Meet

end Stacks.AlgebraicGeometry.TwistGluedProduct

end
