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

/-- **Stacks 00AL's comparison map for the glued twists, at the `n`-th relative twist of Tag
01NR.** Over an open of the relative projective spectrum inside the inverse image of an affine
open `U` of the base, a section of the `n`-th relative twist is a section of the absolute `n`-th
twist on `Proj Γ(U, A)` over the inverse image of that open along the chart.

This is `Stacks.AlgebraicGeometry.GluedTwistAlgebra.chartSections` at the pieces of Tag 01NR's
twist datum. The identification of those pieces with Tag 01NO's glued twists is a chain of delta
steps through the structure literals the twist datum is assembled from, and is taken **here**, in
a definition with nothing else in it; everything below is stated in this vocabulary, so the chain
is never traversed again. It is the component of `relativeTwistIso`, so the chain is taken at the
level of sheaves. -/
public def toGluedSection (n : ℤ) {V : (relativeProj A).scheme.Opens}
    (x : (relativeTwist A n).val.obj (op V)) :
    (gluedTwist A n (ProjTwistCocycle.isNestedCocycle A n)).val.obj (op V) :=
  (relativeTwistIso A n).hom.val.app (op V) x

/-- `toGluedSection` commutes with the restriction maps. -/
public theorem toGluedSection_map (n : ℤ) {V W : (relativeProj A).scheme.Opens} (h : W ≤ V)
    (x : (relativeTwist A n).val.obj (op V)) :
    toGluedSection A n ((relativeTwist A n).val.map (homOfLE h).op x) =
      (gluedTwist A n (ProjTwistCocycle.isNestedCocycle A n)).val.map (homOfLE h).op
        (toGluedSection A n x) :=
  PresheafOfModules.naturality_apply (relativeTwistIso A n).hom.val (homOfLE h).op x

/-- **Stacks 00AL's comparison map for the glued twists, at the `n`-th relative twist.** -/
public def relativeChartSections (n : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ GluedTwistAlgebra.cover A m)
    (x : (relativeTwist A n).val.obj (op V)) :
    (GluedTwistAlgebra.chartModule A n m).obj (op V) :=
  GluedTwistAlgebra.chartSections A n (ProjTwistCocycle.isNestedCocycle A n) m hV
    (toGluedSection A n x)

/-- The comparison map at the relative twist is Stacks 00AL's comparison map of the glued twist,
by definition. -/
public theorem relativeChartSections_eq (n : ℤ) (m : S.affineOpens)
    {V : (relativeProj A).scheme.Opens} (hV : V ≤ GluedTwistAlgebra.cover A m)
    (x : (relativeTwist A n).val.obj (op V)) :
    relativeChartSections A n m hV x
      = GluedTwistAlgebra.chartSections A n (ProjTwistCocycle.isNestedCocycle A n) m hV
          (toGluedSection A n x) :=
  rfl

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
