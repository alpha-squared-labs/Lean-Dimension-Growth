/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
public import StacksFrontier.AlgebraicGeometry.Properties.ConnectedNormalIsIntegral

/-!
# Connected normal schemes are integral

A locally Noetherian normal scheme is a disjoint union of normal integral schemes
(Tag 033N), so a connected one is integral. A scheme smooth over a field is normal
(`AlgebraicGeometry.isNormal_of_smooth_over_field`), so a connected scheme smooth over a field is
integral.

## Main results

* `AlgebraicGeometry.isIntegral_of_isNormal_of_connectedSpace` — a connected locally Noetherian
  normal scheme is integral.
* `AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace` — a connected scheme smooth over a
  field is integral.

## References

* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
* [Stacks Project, Tag 033I](https://stacks.math.columbia.edu/tag/033I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **A connected scheme smooth over a field is integral.** -/
theorem isIntegral_of_smooth_of_connectedSpace {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] : IsIntegral X :=
  have := isNormal_of_smooth_over_field f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_isNormal_of_connectedSpace X

end AlgebraicGeometry
