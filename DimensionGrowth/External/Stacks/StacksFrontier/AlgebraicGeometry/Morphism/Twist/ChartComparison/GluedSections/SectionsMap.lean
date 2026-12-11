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

public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.GluedSections.ChartValues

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

/-- **The chart comparison morphism acts on the sections over an open inside the inverse image of
the affine open by Stacks 00AL's comparison map.** The unit factor restricts to the image of the
preimage, which is the open itself there, and the two transports along that equality of opens
cancel. -/
public theorem chartTheta_app (n : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ GluedTwistAlgebra.cover A m)
    (s : (relativeTwist A n).val.obj (op V)) :
    (chartTheta A n m).val.app (op V) s = relativeChartSections A n m hV s := by
  have hWV : (relativeProj A).chart (m.val : S.Opens) m.property ''ᵁ
      ((relativeProj A).chart (m.val : S.Opens) m.property ⁻¹ᵁ V) ≤ V :=
    ((relativeProj A).chart (m.val : S.Opens) m.property).image_preimage_le V
  refine Eq.trans (congrArg (fun φ : relativeTwist A n ⟶
      (Scheme.Modules.pushforward ((relativeProj A).chart (m.val : S.Opens) m.property)).obj
        (twistingSheaf (A.grading (m.val : S.Opens)) n) => φ.val.app (op V) s)
    (chartTheta_eq A n m)) ?_
  refine Eq.trans (restrictUnit_comp_map_app ((relativeProj A).chart (m.val : S.Opens) m.property)
    (relativeTwist A n) (twistingSheaf (A.grading (m.val : S.Opens)) n)
    ((GluedTwistAlgebra.twistDataOfGradedAlgebra A).chartData.chartIso
      (m.val : S.Opens) m.property n) V s) ?_
  refine Eq.trans (chartData_chartIso_hom_app A n m
    ((relativeProj A).chart (m.val : S.Opens) m.property ⁻¹ᵁ V) (hWV.trans hV) _) ?_
  refine Eq.trans (congrArg (fun z =>
    (twistingSheaf (A.grading (m.val : S.Opens)) n).val.restrictₛₗ
      (eqToHom (((relativeProj A).chart (m.val : S.Opens) m.property).preimage_image_eq
        ((relativeProj A).chart (m.val : S.Opens) m.property ⁻¹ᵁ V)).symm).op
      (GluedTwistAlgebra.chartSections A n (ProjTwistCocycle.isNestedCocycle A n) m
        (hWV.trans hV) z))
    (toGluedSection_map A n hWV s)) ?_
  refine Eq.trans (congrArg (fun z =>
    (twistingSheaf (A.grading (m.val : S.Opens)) n).val.restrictₛₗ
      (eqToHom (((relativeProj A).chart (m.val : S.Opens) m.property).preimage_image_eq
        ((relativeProj A).chart (m.val : S.Opens) m.property ⁻¹ᵁ V)).symm).op z)
    (GluedTwistAlgebra.chartSections_resLE A n (ProjTwistCocycle.isNestedCocycle A n) m hV hWV
      (toGluedSection A n s))) ?_
  exact PresheafOfModules.map_map_eq_self
    (twistingSheaf (A.grading (m.val : S.Opens)) n).val _ _
    (GluedTwistAlgebra.chartSections A n (ProjTwistCocycle.isNestedCocycle A n) m hV
      (toGluedSection A n s))


/-! ### Tag 01NO's comparison between the two chart identifications -/

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
