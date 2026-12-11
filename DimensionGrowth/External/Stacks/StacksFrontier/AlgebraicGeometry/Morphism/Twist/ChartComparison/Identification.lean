/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.NestedCharts
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.ChartComparison.NestedMaps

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

variable {X X' Y : Scheme.{u}}
open PushforwardCocycle in
private theorem transpose_cocycle_converse (α : X ⟶ X') (β : X' ⟶ Y) (γ : X ⟶ Y) (hγ : α ≫ β = γ)
    (M : Y.Modules) (N' : X'.Modules) (N : X.Modules)
    (ψβ : (Scheme.Modules.pullback β).obj M ⟶ N')
    (ψα : (Scheme.Modules.pullback α).obj N' ⟶ N)
    (ψγ : (Scheme.Modules.pullback γ).obj M ⟶ N)
    (p : (Scheme.Modules.pushforward β).obj N' ⟶ (Scheme.Modules.pushforward γ).obj N)
    (hcomp : transpose β M ψβ ≫ p = transpose γ M ψγ)
    (hp : p = (Scheme.Modules.pushforward β).map (transpose α N' ψα) ≫
      (Scheme.Modules.pushforwardCongr hγ).hom.app N) :
    (Scheme.Modules.pullbackCongr hγ).inv.app M ≫ (Scheme.Modules.pullbackComp α β).inv.app M ≫
      (Scheme.Modules.pullback α).map ψβ ≫ ψα = ψγ := by
  apply transpose_injective γ M
  exact (transpose_cocycle α β γ hγ M N' N ψβ ψα _ rfl).symm.trans ((congrArg
    (_ ≫ ·) hp.symm).trans hcomp)

/-- **The chart identification of Tag 01NR over the smaller of a nested pair of affine opens of
the base is the one over the larger, pulled back along the chart transition and followed by Tag
01NO's twist comparison.**

This is the two-chart compatibility of Tag 01NR's chart identifications. It is proved by
transposing: the adjoint transpose of the composite on the left is, by
`Stacks.AlgebraicGeometry.PushforwardCocycle.transpose_cocycle`, the chart comparison over the
larger affine open followed by Tag 01NO's pushed-forward comparison, and that composite is the
chart comparison over the smaller one by
`Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTheta_comp_pushNested`. The transpose is a bijection,
so the identity of the transposes is the identity of the two morphisms out of the inverse
image. -/
public theorem chartTwistIso_hom_eq (n : ℤ) (T U : S.affineOpens)
    (h : (T.val : S.Opens) ≤ (U.val : S.Opens)) :
    (Scheme.Modules.pullbackCongr
            ((relativeProj A).chart_transition (T.val : S.Opens) (U.val : S.Opens) h T.property
              U.property)).inv.app (relativeTwist A n) ≫
        (Scheme.Modules.pullbackComp
            (projInclusionMap A (T.val : S.Opens) (U.val : S.Opens) h T.property U.property)
            ((relativeProj A).chart (U.val : S.Opens) U.property)).inv.app (relativeTwist A n) ≫
        (Scheme.Modules.pullback
            (projInclusionMap A (T.val : S.Opens) (U.val : S.Opens) h T.property U.property)).map
            (chartTwistIso A n U).hom ≫
        (ProjInclusionTwist.projInclusionTwistIso A (T.val : S.Opens) (U.val : S.Opens) h T.property
            U.property
            n).hom =
      (chartTwistIso A n T).hom := by
  have hcomp := chartTheta_comp_pushNested A n T U h
  rw [chartTheta_transpose, chartTheta_transpose] at hcomp
  exact transpose_cocycle_converse
    (projInclusionMap A T.val U.val h T.property U.property)
    ((relativeProj A).chart U.val U.property) ((relativeProj A).chart T.val T.property)
    ((relativeProj A).chart_transition T.val U.val h T.property U.property)
    (relativeTwist A n) (twistingSheaf (A.grading U.val) n) (twistingSheaf (A.grading T.val) n)
    (chartTwistIso A n U).hom (ProjInclusionTwist.projInclusionTwistIso A T.val U.val h T.property
      U.property n).hom
    (chartTwistIso A n T).hom (pushNested A T.val U.val h T.property U.property n)
    hcomp (pushNested_eq A T.val U.val h T.property U.property n)

end Theta
end Stacks.AlgebraicGeometry.Tag07ZGTwist
end
