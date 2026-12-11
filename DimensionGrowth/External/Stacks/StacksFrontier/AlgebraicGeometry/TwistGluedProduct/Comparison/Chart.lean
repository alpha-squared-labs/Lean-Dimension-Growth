/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.TwistGluedProduct.Comparison.ChartValue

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

/-! ### Tag 01NO's chart-level comparison, at a point -/

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- **Tag 01NO's chart comparison carries the canonical product of two absolute twist sections to
the product of their images.** The fibre comparison is a ring homomorphism and the product is
pointwise, so this is `map_mul` at every point. -/
public theorem chartLeg_mul (i j : ℤ)
    {T : (AlgebraicGeometry.Proj (A.grading W)).Opens}
    {T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (hq : T = projInclusionMap A W U h hW hU ⁻¹ᵁ T₀)
    (k : projInclusionMap A W U h hW hU ''ᵁ T ⟶ T₀)
    (a : (twistingSheaf (A.grading U) i).val.obj (op T₀))
    (b : (twistingSheaf (A.grading U) j).val.obj (op T₀)) :
    chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU (i + j)) k
        (absoluteTwistProduct (A.grading U) i j T₀ a b)
      = absoluteTwistProduct (A.grading W) i j T
          (chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU i) k a)
          (chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU j) k b) := by
  refine Subtype.ext (funext fun y => ?_)
  have hm := mem_mapDomain_of_section (A.grading U) (A.grading W) (A.res h)
    (projInclusionTopSection A W U h hW hU) (projInclusionTopSection_ι A W U h hW hU) y.val
  have hbp := image_mem_of_image_le A W U h hW hU T T₀ k y hm
  refine Eq.trans (chartLeg_val A W U h hW hU (i + j) hq k _ y hm hbp) ?_
  refine Eq.trans (congrArg (twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩)
    (TwistRigidity.absoluteTwistProduct_apply (A.grading U) i j T₀ a b
      ⟨basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩, hbp⟩)) ?_
  refine Eq.trans
    (map_mul (twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩) _ _) ?_
  refine Eq.trans ?_ (TwistRigidity.absoluteTwistProduct_apply (A.grading W) i j T _ _ y).symm
  exact congrArg₂ (· * ·)
    (chartLeg_val A W U h hW hU i hq k a y hm hbp).symm
    (chartLeg_val A W U h hW hU j hq k b y hm hbp).symm

/-- **Tag 01NO's chart comparison carries the unit section of the degree-zero twist to the unit
section.** The fibre comparison is a ring homomorphism and the unit section has the value `1` at
every point, so this is `map_one` at every point. -/
public theorem chartLeg_one
    {T : (AlgebraicGeometry.Proj (A.grading W)).Opens}
    {T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (hq : T = projInclusionMap A W U h hW hU ⁻¹ᵁ T₀)
    (k : projInclusionMap A W U h hW hU ''ᵁ T ⟶ T₀) :
    chartLeg (projInclusionMap A W U h hW hU) (restrictTwistIso A W U h hW hU 0) k
        (absoluteTwistUnit (A.grading U) T₀)
      = absoluteTwistUnit (A.grading W) T := by
  refine Subtype.ext (funext fun y => ?_)
  have hm := mem_mapDomain_of_section (A.grading U) (A.grading W) (A.res h)
    (projInclusionTopSection A W U h hW hU) (projInclusionTopSection_ι A W U h hW hU) y.val
  have hbp := image_mem_of_image_le A W U h hW hU T T₀ k y hm
  refine Eq.trans (chartLeg_val A W U h hW hU 0 hq k _ y hm hbp) ?_
  refine Eq.trans (congrArg (twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩)
    (ThetaMultiplicative.absoluteTwistUnit_apply (A.grading U) T₀
      ⟨basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩, hbp⟩)) ?_
  exact (map_one (twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩)).trans
    (ThetaMultiplicative.absoluteTwistUnit_apply (A.grading W) T y).symm

end Chart

end Stacks.AlgebraicGeometry.TwistGluedProduct

end
