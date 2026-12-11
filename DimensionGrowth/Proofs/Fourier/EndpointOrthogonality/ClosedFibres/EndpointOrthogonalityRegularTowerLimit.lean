/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerCoordinates

/-! The actual categorical limit and its prescribed coefficient specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k]
local notation "Λ" => Integral k
local notation "M" => ModuleCat.{0} (Λ)
local notation "V" => ModuleCat.of (Λ) (Λ)
local notation "D" => regularCoefficientDiagram k

/-- The actual group-ring quotient as a map of integral modules. -/
def regularQuotientMap (a : ℕ) : V ⟶ regularLevelModule k a := by
  letI : Module (Integral k) (Level k a) := Module.compHom _ (modPow k a)
  exact ModuleCat.ofHom {
    toFun := modPow k a
    map_add' := map_add _
    map_smul' := fun r x ↦ (modPow k a).map_mul r x }

/-- The cone of actual integral coefficient reductions. -/
def regularCoefficientCone : Cone (D) where
  pt := V
  π := {
    app := fun a ↦ regularQuotientMap k a.unop
    naturality := fun {a b} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (DFunLike.congr_fun (reduce_comp_modPow k f.unop.le) x).symm }

theorem regularCoefficientCone_projection (a : ℕᵒᵖ) (x : Λ) :
    limit.π (D) a (limit.lift (D) (regularCoefficientCone k) x) = modPow k a.unop x :=
  ConcreteCategory.congr_hom (limit.lift_π (regularCoefficientCone k) a) x

/-- The categorical inverse limit of the regular finite coefficient modules
is the integral group ring as a module over itself. -/
@[no_expose] def regularCoefficientLimit : V ≅ limit (D) := by
  let u := limit.lift (D) (regularCoefficientCone k)
  have : IsIso u := (ConcreteCategory.isIso_iff_bijective _).mpr (by
    constructor
    · intro x y eq
      apply modPow_ext k
      exact fun a ↦ ((regularCoefficientCone_projection k (op a) x).symm.trans
        (congrArg (limit.π (D) (op a)) eq)).trans (regularCoefficientCone_projection k (op a) y)
    · intro y
      let v (a : ℕ) : Level k a := limit.π (D) (op a) y
      have coh (m n : ℕ) (le : m ≤ n) : reduce k le (v n) = v m :=
        ConcreteCategory.congr_hom (limit.w (D) (homOfLE le).op) y
      obtain ⟨x,hx,_⟩ := existsUnique_integral k v coh
      exact ⟨x,Concrete.limit_ext (D) _ _ fun a ↦ (regularCoefficientCone_projection k a x).trans (hx a.unop)⟩)
  exact asIso u

/-- Compatible finite coordinates give the full integral regular module
before any character specialization. -/
@[no_expose] def regularTowerLimit (T : ℕᵒᵖ ⥤ M)
    (step : ∀ a : ℕ, Epi (T.map (homOfLE a.le_succ).op))
    (coord : ∀ a : ℕ, Nonempty (regularLevelModule k a ≅ T.obj (op a))) : V ≅ limit T :=
  regularCoefficientLimit k ≪≫ HasLimit.isoOfNatIso (regularTowerIso k T step coord)

end DimensionGrowth.EndpointOrthogonality
