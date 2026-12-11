/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The cartesian square of an inverse image of a closed subscheme. -/
@[expose] public section
open CategoryTheory
universe u
namespace AlgebraicGeometry

/-- The closed subscheme cut out by the inverse image `I.comap g'` of an ideal sheaf `I` on `X`
along an arbitrary morphism `g' : X' ⟶ X` is the fibre product over `X` of `X'` with the closed
subscheme cut out by `I`. -/
public theorem isPullback_comap_subschemeι {X' X : Scheme.{u}} (I : X.IdealSheafData)
    (g' : X' ⟶ X) :
    IsPullback (Scheme.IdealSheafData.subschemeMap _ _ g' (I.le_map_comap g'))
      (I.comap g').subschemeι I.subschemeι g' :=
  (isPullback_of_isClosedImmersion (I.comap g').subschemeι I.subschemeι
    (Scheme.IdealSheafData.subschemeMap _ _ g' (I.le_map_comap g')) g' (by simp)
    (by simp [Scheme.IdealSheafData.ker_subschemeι])).flip

end AlgebraicGeometry
