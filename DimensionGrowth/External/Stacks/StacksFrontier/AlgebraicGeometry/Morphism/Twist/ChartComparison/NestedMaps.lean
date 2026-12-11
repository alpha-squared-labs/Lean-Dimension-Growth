/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.NestedCharts
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.NestedSections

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

/-- **The chart comparison over the smaller affine open of the base is the chart comparison over
the larger one followed by Tag 01NO's pushed-forward twist comparison.** Checked on the sections
over the opens inside the inverse image of the smaller affine open, which determine a morphism
into the direct image along its chart, since there the inverse image along the chart does not
shrink. -/
public theorem chartTheta_comp_pushNested (n : ℤ) (T U : S.affineOpens)
    (h : (T.val : S.Opens) ≤ (U.val : S.Opens)) :
    chartTheta A n U ≫ pushNested A (T.val : S.Opens) (U.val : S.Opens) h T.property U.property n
      = chartTheta A n T := by
  have hpre : GluedTwistAlgebra.cover A T ≤ GluedTwistAlgebra.cover A U :=
    (relativeProj A).toBase.preimage_mono h
  refine hom_ext_of_resLE_injective
    (W₀ := GluedTwistAlgebra.cover A T)
    (fun V => injective_pushforward_resLE ((relativeProj A).chart (T.val : S.Opens) T.property)
      (twistingSheaf (A.grading (T.val : S.Opens)) n) inf_le_left ?_) ?_
  · rw [Scheme.Hom.preimage_inf, chart_preimage_toBase_preimage A (T.val : S.Opens) T.property,
      inf_top_eq]
  · intro V hVT s
    refine Eq.trans ?_ (chartTheta_app A n T hVT s).symm
    refine Eq.trans (comp_val_app_apply (chartTheta A n U)
      (pushNested A (T.val : S.Opens) (U.val : S.Opens) h T.property U.property n) V s) ?_
    refine Eq.trans (congrArg (fun z =>
      (pushNested A (T.val : S.Opens) (U.val : S.Opens) h T.property U.property n).val.app (op V) z)
      (chartTheta_app A n U (hVT.trans hpre) s)) ?_
    exact pushNested_relativeChartSections A n T U h V hVT (hVT.trans hpre) s

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
