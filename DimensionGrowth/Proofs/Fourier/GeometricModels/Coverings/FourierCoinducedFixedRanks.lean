/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicScalarInduction
public import TauCeti.RepresentationTheory.LevelForms.Basic

/-! Fixed spaces of the induced character on each inertia subgroup are
products of the fixed lines at the double-coset stabilizers. -/
public noncomputable section
open Module MulOpposite TauCeti
open scoped Classical
namespace DimensionGrowth.Fourier
open ArtinSchreierInfinity
variable {S G : Type} [Field S] [Group G] (H I : Subgroup G)
  {V : Type} [AddCommGroup V] [Module S V]

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "back" => (MulEquiv.inv' H).symm.toMonoidHom

/-- Inverting the argument converts right-invariant coinduced functions into
the left-invariant level forms evaluated by the double-coset formula. -/
def coindFixedEquivLevel (ρ : Representation S H V) :
    (Representation.invariants ((Representation.coind H.subtype ρ).comp I.subtype)) ≃ₗ[S]
      (Representation.levelForms (ρ.comp (back)) I) where
  toFun f := ⟨fun g ↦ f.val.val g⁻¹, by
    rw [Representation.mem_levelForms_iff]
    constructor
    · intro γ hγ g
      have a := congrArg (fun z : Representation.coindV H.subtype ρ ↦ z.val g⁻¹)
        (f.property (⟨γ⁻¹,I.inv_mem hγ⟩ : I))
      change f.val.val (g⁻¹ * γ⁻¹) = f.val.val g⁻¹ at a
      simpa only [mul_inv_rev] using a
    · intro u g
      exact (mul_inv_rev g (u : G)) ▸ f.val.property u⁻¹ g⁻¹⟩
  invFun f := ⟨⟨fun g ↦ f.val g⁻¹, fun h g ↦ by
    dsimp only
    rw [mul_inv_rev]
    exact (Representation.mem_levelForms_iff.mp f.property).2 h⁻¹ g⁻¹ |>.trans (by simp)⟩, fun i ↦ by
    apply Subtype.ext
    funext g
    change f.val (g * (i : G))⁻¹ = f.val g⁻¹
    rw [mul_inv_rev]
    exact (Representation.mem_levelForms_iff.mp f.property).1 _ (I.inv_mem i.property) g⁻¹⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x ↦ congrArg f.val.val (inv_inv x)))
  right_inv f := Subtype.ext (funext fun x ↦ congrArg f.val (inv_inv x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem scalarInvariants_eq {A B : Type} [Group A] [Group B] (χ ψ : A →* Sˣ)
    (same : χ.ker = ψ.ker) (φ : B →* A) :
    Representation.invariants ((characterLine χ).comp φ) =
      Representation.invariants ((characterLine ψ).comp φ) := by
  ext v
  by_cases hv : v = 0
  · simp [hv]
  · have fix (η : A →* Sˣ) : v ∈ Representation.invariants ((characterLine η).comp φ) ↔
        ∀ b, φ b ∈ η.ker := by
      constructor
      · intro h b
        apply Units.ext
        exact mul_right_cancel₀ hv ((h b).trans (one_mul v).symm)
      · intro h b
        change (η (φ b) : S) * v = v
        rw [show η (φ b) = 1 from h b, Units.val_one, one_mul]
    rw [fix,fix,same]

/-- Two scalar characters with the same kernel give fixed spaces of equal
dimension after induction, for every subgroup of the ambient group. -/
theorem coindFixed_finrank_eq_of_ker_eq (χ ψ : H →* Sˣ) (same : χ.ker = ψ.ker) :
    finrank S (Representation.invariants ((Representation.coind H.subtype (characterLine χ)).comp I.subtype)) =
      finrank S (Representation.invariants ((Representation.coind H.subtype (characterLine ψ)).comp I.subtype)) := by
  let c := fun q : DoubleCoset.Quotient (I : Set G) H ↦ q.out
  let e (η : H →* Sˣ) := (coindFixedEquivLevel H I (characterLine η)).trans
    (Representation.levelFormsEquivPi ((characterLine η).comp (back)) I c DoubleCoset.out_eq')
  refine ((e χ).trans ((LinearEquiv.piCongrRight fun q ↦ LinearEquiv.ofEq _ _ ?_).trans (e ψ).symm)).finrank_eq
  exact scalarInvariants_eq χ ψ same ((back).comp
    (MonoidHom.op ((mackeySubgroup (c q)⁻¹ I H).subgroupOf H).subtype))

end DimensionGrowth.Fourier
