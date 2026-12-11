/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.NestedCharts
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.Sections

public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.GluedSections.Adjunction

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

/-- **Tag 01NR's chart identification on the sections over an open of the chart**: the chart
comparison of the glued twists at the image open, carried back along
`chart ⁻¹ᵁ (chart ''ᵁ W) = W`.

The section is taken over the image open, which is what a section of the restriction over `W`
is, and read in the glued twist through `toGluedSection`: passed to the chart comparison as it
is, the kernel would identify the relative twist with the glued twist on sections, by evaluating
both. -/
public theorem chartData_chartIso_hom_app (n : ℤ) (m : S.affineOpens)
    (W : (AlgebraicGeometry.Proj (A.grading (m.val : S.Opens))).Opens)
    (hW : (relativeProj A).chart (m.val : S.Opens) m.property ''ᵁ W ≤ GluedTwistAlgebra.cover A m)
    (x : (relativeTwist A n).val.obj
      (op ((relativeProj A).chart (m.val : S.Opens) m.property ''ᵁ W))) :
    ((GluedTwistAlgebra.twistDataOfGradedAlgebra A).chartData.chartIso
          (m.val : S.Opens) m.property n).hom.val.app (op W) x
      = (twistingSheaf (A.grading (m.val : S.Opens)) n).val.restrictₛₗ
          (eqToHom
              (((relativeProj A).chart (m.val : S.Opens) m.property).preimage_image_eq W).symm).op
          (GluedTwistAlgebra.chartSections A n
            (ProjTwistCocycle.isNestedCocycle A n) m hW (toGluedSection A n x)) :=
  rfl

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
