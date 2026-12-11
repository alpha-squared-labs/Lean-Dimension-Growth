/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.NestedCharts
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.GluedSections

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.RelativeProjMapDomain
open Stacks.AlgebraicGeometry.Tag07ZGMorphism

namespace Stacks.AlgebraicGeometry.Tag07ZGTwist


universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

variable (ψ : SheafGradedAlgebraHom A B)

/-! ### The chart comparison as a morphism on the relative Proj -/

section Theta

open Stacks.AlgebraicGeometry.ChartTransRelativeProj

variable (A)

/-- `cmpNested_chartSections` at the `n`-th relative twist of Tag 01NR, whose glued pieces are
Tag 01NO's glued twists for the nested cocycle of `Stacks.AlgebraicGeometry.ProjTwistCocycle`.
The identification of the two is a chain of delta steps through the structure literals of the
twist datum and is taken here, in a statement with nothing else in it. -/
public theorem cmpNested_relativeChartSections (n : ℤ) (m l : S.affineOpens)
    (h : (l.val : S.Opens) ≤ (m.val : S.Opens)) (V : (relativeProj A).scheme.Opens)
    (hVl : V ≤ GluedTwistAlgebra.cover A l) (hVm : V ≤ GluedTwistAlgebra.cover A m)
    (x : (relativeTwist A n).val.obj (op V)) :
    (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n).app V hVl
        (relativeChartSections A n m hVm x)
      = relativeChartSections A n l hVl x := by
  refine Eq.trans (congrArg
    (fun z =>
        (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n).app V hVl z)
    (relativeChartSections_eq A n m hVm x)) ?_
  refine Eq.trans (cmpNested_chartSections A n (ProjTwistCocycle.isNestedCocycle A n) m l h V
    hVl hVm (toGluedSection A n x)) ?_
  exact (relativeChartSections_eq A n l hVl x).symm

/-- **Tag 01NO's pushed-forward twist comparison carries the chart comparison of the glued twists
over the larger affine open of the base to the one over the smaller**, on the sections over an
open inside the inverse image of the smaller one. This is
`Stacks.AlgebraicGeometry.Tag07ZGTwist.cmpNested_chartSections_relativeTwist` with the local
isomorphism traded for the morphism it is built from, by
`Stacks.AlgebraicGeometry.ChartTransRelativeProj.cmpNested_app`. -/
public theorem pushNested_relativeChartSections (n : ℤ) (T U : S.affineOpens)
    (h : (T.val : S.Opens) ≤ (U.val : S.Opens)) (V : (relativeProj A).scheme.Opens)
    (hVT : V ≤ GluedTwistAlgebra.cover A T) (hVU : V ≤ GluedTwistAlgebra.cover A U)
    (x : (relativeTwist A n).val.obj (op V)) :
    (pushNested A (T.val : S.Opens) (U.val : S.Opens) h T.property U.property n).val.app (op V)
        (relativeChartSections A n U hVU x)
      = relativeChartSections A n T hVT x := by
  refine Eq.trans (cmpNested_app A (T.val : S.Opens) (U.val : S.Opens) h T.property
      U.property n V hVT
    (relativeChartSections A n U hVU x)).symm ?_
  exact cmpNested_relativeChartSections A n U T h V hVT hVU x

/-- The inverse image along a chart of the inverse image of that chart's affine open of the base
is everything: the chart's image is that inverse image. -/
public theorem chart_preimage_toBase_preimage (U : S.Opens) (hU : IsAffineOpen U) :
    (relativeProj A).chart U hU ⁻¹ᵁ ((relativeProj A).toBase ⁻¹ᵁ U) = ⊤ := by
  rw [← RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU]
  exact ((relativeProj A).chart U hU).preimage_image_eq ⊤

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
