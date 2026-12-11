/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Reduction
public import StacksFrontier.AlgebraicGeometry.Scheme.Reduction
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksCore.Tactic.EgaSgaAttribute

/-! Morphism and finiteness instances of the scheme reduction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The reduction of a scheme is universally homeomorphic to the scheme through `X_red ⟶ X`:
this is Stacks 054M for the closed subscheme cut out by the nilradical. -/
@[ega "I 5.1.3" "partial", ega "IV 2.4.8" "(ii)"]
instance universalHomeomorphism_reductionι : UniversalHomeomorphism X.reductionι :=
  inferInstanceAs (UniversalHomeomorphism X.nilradical.subschemeι)

/-- `X_red ⟶ X` is surjective, as a morphism property. -/
@[ega "I 5.1.3" "partial"]
instance reductionι_surjective : Surjective X.reductionι :=
  ⟨X.surjective_reductionι⟩

/-- The reduction of a locally Noetherian scheme is locally Noetherian: `X_red ⟶ X` is a closed
immersion, hence locally of finite type. -/
instance isLocallyNoetherian_reduction [IsLocallyNoetherian X] :
    IsLocallyNoetherian X.reduction :=
  LocallyOfFiniteType.isLocallyNoetherian X.reductionι

end AlgebraicGeometry.Scheme
