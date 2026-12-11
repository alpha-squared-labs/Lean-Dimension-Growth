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

public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.GluedSections.SectionsMap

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

/-- Tag 01NO's twist comparison of Tag 01NO, pushed forward to the relative projective spectrum,
is the generic pushed-forward comparison of
`Stacks.AlgebraicGeometry.PushforwardCocycle.pushComparison` at the chart transition. -/
public theorem pushNested_eq_pushComparison (T U : S.Opens) (h : T ≤ U) (hT : IsAffineOpen T)
    (hU : IsAffineOpen U) (n : ℤ) :
    pushNested A T U h hT hU n =
      PushforwardCocycle.pushComparison (projInclusionMap A T U h hT hU)
        ((relativeProj A).chart U hU) ((relativeProj A).chart_transition T U h hT hU)
        (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading T) n)
        (ProjInclusionTwist.projInclusionTwistIso A T U h hT hU n) :=
  rfl

/-- **Tag 01NO's pushed-forward twist comparison is the direct image of the transpose of Tag
01NO's twist isomorphism**, followed by the congruence isomorphism for the chart transition. The
pseudofunctoriality factor of the direct image is the identity, by
`Stacks.AlgebraicGeometry.PushforwardCocycle.pushforwardComp_hom_app_eq_id`. -/
public theorem pushNested_eq (T U : S.Opens) (h : T ≤ U) (hT : IsAffineOpen T)
    (hU : IsAffineOpen U) (n : ℤ) :
    pushNested A T U h hT hU n =
      (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).map
          (PushforwardCocycle.transpose (projInclusionMap A T U h hT hU)
            (twistingSheaf (A.grading U) n)
            (ProjInclusionTwist.projInclusionTwistIso A T U h hT hU n).hom) ≫
        (Scheme.Modules.pushforwardCongr
            ((relativeProj A).chart_transition T U h hT hU)).hom.app
          (twistingSheaf (A.grading T) n) := by
  refine Eq.trans (pushNested_eq_pushComparison A T U h hT hU n) ?_
  refine Eq.trans (PushforwardCocycle.pushComparison_eq_transpose
    (projInclusionMap A T U h hT hU) ((relativeProj A).chart U hU)
    ((relativeProj A).chart_transition T U h hT hU) (twistingSheaf (A.grading U) n)
    (twistingSheaf (A.grading T) n)
    (ProjInclusionTwist.projInclusionTwistIso A T U h hT hU n)) ?_
  exact CategoryTheory.whisker_eq _
    (pushforwardCompCongr_eq_pushforwardCongr (projInclusionMap A T U h hT hU)
      ((relativeProj A).chart U hU) ((relativeProj A).chart_transition T U h hT hU)
      (twistingSheaf (A.grading T) n))

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
