/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedIdentity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BasePasting.EtalePasting

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.EtaleCohomology.SmoothBaseChange

attribute [local instance] HasDerivedCategory.standard

/-- **The base change map of a square whose vertical morphism and right vertical morphism are
identities is invertible**, in every degree: its derived comparison is the composite of the two
comparisons of the inverse images along the identities with the identity functor. -/
theorem isIso_higherBaseChangeMapAb_id {X Y : Scheme.{u}} (h : Y ⟶ X) (w : h ≫ 𝟙 X = 𝟙 Y ≫ h)
    (q : ℕ) (F : Sheaf (smallEtaleTopology Y) Ab.{u + 1}) :
    IsIso ((higherBaseChangeMapAb (𝟙 X) h h (𝟙 Y) w q).app F) := by
  refine isIso_higherBaseChangeMapAb_app_of_isIso_derived (𝟙 X) h h (𝟙 Y) w F ?_ q
  rw [smallEtaleDerivedBaseChangeAb_id_app h (𝟙 X) (𝟙 Y) rfl rfl w]
  infer_instance

end Stacks.EtaleCohomology.SmoothBaseChange

end
