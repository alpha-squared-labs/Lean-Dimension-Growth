/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGroupRingDual
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Recovering a free group-ring module from its binary boundary coordinates.
Evaluation at the origin of each regular orbit is a group-ring functional. -/

@[expose] public noncomputable section
open scoped TensorProduct Classical
namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
variable {R k I M : Type} [CommRing R] [Field k] [Fintype k] [AddCommGroup M]
local notation "Λ" => Ring k R
variable [Module R M] [Module (Ring k R) M] [IsScalarTower R (Ring k R) M]
variable (c : M ≃ₗ[R] ((I × k) → R)) (label : k ≃ k)

/-- It suffices to know the translated value at label zero of each orbit.
The permutation `label` allows either orientation of the additive coordinate. -/
def regularBoundaryEquiv
    (orbit : ∀ (a : k) (x : M) (i : I), c ((universal k R (-a)) • x) (i,0)=c x (i,label a)) :
    M ≃ₗ[Λ] (I → Λ) := by
  let p (i : I) : M →ₗ[R] R := (LinearMap.proj (i,0)).comp c.toLinearMap
  let f : M →ₗ[Λ] (I → Λ) := LinearMap.pi (fun i ↦ groupValuedFunctional (p i))
  have entry (x : M) (i : I) (a : k) : (f x i).coeff (Multiplicative.ofAdd a)=c x (i,label a) :=
    orbit a x i
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y eq
    apply c.injective
    funext t
    obtain ⟨i,a⟩ := t
    obtain ⟨a,rfl⟩ := label.surjective a
    exact (entry x i a).symm.trans ((congrArg (fun z : I → Λ ↦ (z i).coeff (Multiplicative.ofAdd a)) eq).trans (entry y i a))
  · intro z
    let g : (I × k) → R := fun t ↦ (z t.1).coeff (Multiplicative.ofAdd (label.symm t.2))
    refine ⟨c.symm g,?_⟩
    funext i
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro a
    rw [show a=Multiplicative.ofAdd a.toAdd from rfl,entry,c.apply_symm_apply]
    change (z i).coeff (Multiplicative.ofAdd (label.symm (label a.toAdd)))=(z i).coeff a
    rw [label.symm_apply_apply]
    rfl

omit [Fintype k] [Module R M] [IsScalarTower R (Ring k R) M] in
/-- Extending the group-ring coefficients of a free regular-orbit module
along *any* character value field contributes one dimension per orbit. -/
theorem regularBoundary_specialization_finrank [Finite I] (e : M ≃ₗ[Λ] (I → Λ))
    {F : Type} [Field F] (η : Λ →+* F) :
    letI := η.toAlgebra
    Module.finrank F (F ⊗[Λ] M)=Nat.card I := by
  let := η.toAlgebra
  let := Fintype.ofFinite I
  let b := (Pi.basisFun Λ I).map e.symm
  rw [Module.finrank_eq_card_basis (b.baseChange F),Nat.card_eq_fintype_card]

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
