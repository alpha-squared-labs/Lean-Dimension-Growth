/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Scalar fields of irreducible residual representations with abelian image. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open ArtinSchreierInfinity
open scoped MonoidAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R G W : Type} [Field R] [Finite R] [Group G] [AddCommGroup W] [Module R W]
  [FiniteDimensional R W] (σ : Representation R G W)

/-- A coefficient field and its scalar action on the original representation. -/
structure ResidualScalarCharacter (σ : Representation R G W) where
  S : Type
  [field : Field S]
  [finite : Finite S]
  [algebra : Algebra R S]
  χ : G →* Sˣ
  identifies : σ.Equiv (residualRestrictScalars R (characterLine χ))
attribute [local instance] ResidualScalarCharacter.field ResidualScalarCharacter.finite ResidualScalarCharacter.algebra

/-- The quotient of the commutative group algebra by a maximal ideal gives the
field of a simple abelian constituent, including when its ground field is nonsplit. -/
theorem residualScalar_of_abelianFactor {H : Type} [CommGroup H] (π : G →* H)
    (τ : Representation R H W) (fac : τ.comp π = σ) (simple : σ.IsIrreducible) :
    Nonempty (ResidualScalarCharacter σ) := by
  classical
  have : Nontrivial W := by
    let := (Representation.irreducible_iff_isSimpleModule_asModule σ).mp simple
    have := IsSimpleModule.nontrivial R[G] σ.asModule
    exact σ.asModuleEquiv.symm.toEquiv.nontrivial
  have : Nontrivial (Subrepresentation τ) := nontrivial_of_ne ⊥ ⊤ fun he ↦
    bot_ne_top (α := Submodule R W) (congrArg Subrepresentation.toSubmodule he)
  have : τ.IsIrreducible := by
    refine ⟨fun Z ↦ ?_⟩
    let Z' : Subrepresentation σ := ⟨Z.toSubmodule,fun g ↦ by
      rw [←fac]; exact Z.apply_mem_toSubmodule (π g)⟩
    rcases simple.eq_bot_or_eq_top Z' with bot | top
    · left
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (Subrepresentation.toSubmodule (ρ:=σ)) bot
    · right
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (Subrepresentation.toSubmodule (ρ:=σ)) top
  obtain ⟨I,max,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R[H] τ.asModule)
  let S := R[H] ⧸ I
  let : Field S := Ideal.Quotient.field I
  let f : W ≃ₗ[R] S := τ.asModuleEquiv.symm.trans (e.restrictScalars R)
  have : Finite W := Module.finite_of_finite R
  have : Finite S := Finite.of_equiv W f.toEquiv
  let χ := (((Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of R H)).comp π).toHomUnits
  refine ⟨⟨S,χ,{ f with isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ ?_ }⟩⟩
  change e (τ.asModuleEquiv.symm (σ g w)) =
    Ideal.Quotient.mk I (MonoidAlgebra.of R H (π g)) * e (τ.asModuleEquiv.symm w)
  rw [← DFunLike.congr_fun fac g]
  change e (τ.asModuleEquiv.symm (τ (π g) w)) = _
  rw [τ.asModuleEquiv_symm_map_rho,map_smul]
  rfl

/-- A prime geometric kernel index guarantees existence of a scalar field
without any splitting or absolute irreducibility assumption. -/
theorem residualScalar_of_primeIndex {p : ℕ} [Fact p.Prime] (order : σ.ker.index = p)
    (simple : σ.IsIrreducible) : Nonempty (ResidualScalarCharacter σ) := by
  let H := Multiplicative (ZMod p)
  let e : G ⧸ σ.ker ≃* H := mulEquivOfPrimeCardEq order (by
    rw [Nat.card_congr (Multiplicative.toAdd : H ≃ ZMod p), Nat.card_zmod])
  let π := e.toMonoidHom.comp (QuotientGroup.mk' σ.ker)
  let τ := (QuotientGroup.lift σ.ker σ le_rfl).comp e.symm.toMonoidHom
  apply residualScalar_of_abelianFactor σ π τ _ simple
  exact MonoidHom.ext fun g ↦ by
    change QuotientGroup.lift σ.ker σ le_rfl (e.symm (e (QuotientGroup.mk g))) = σ g
    rw [e.symm_apply_apply]; rfl

omit [Finite R] [FiniteDimensional R W] in
/-- The scalar field realizes the exact kernel even if its degree is greater than one. -/
theorem ResidualScalarCharacter.ker_eq (v : ResidualScalarCharacter σ) : v.χ.ker = σ.ker := by
  ext g
  have law (w : W) : v.identifies (σ g w) = (v.χ g : v.S) * v.identifies w :=
    LinearMap.congr_fun (v.identifies.isIntertwining' g) w
  change v.χ g = 1 ↔ σ g = 1
  constructor
  · intro one
    exact LinearMap.ext fun w ↦ v.identifies.toLinearEquiv.injective (by
      change v.identifies (σ g w) = v.identifies w
      simpa only [one,Units.val_one,one_mul] using law w)
  · intro one
    obtain ⟨w,hw⟩ := v.identifies.toLinearEquiv.surjective 1
    apply Units.ext
    have h := law w
    rw [one] at h
    change v.identifies w = (v.χ g : v.S) * v.identifies w at h
    change v.identifies w = 1 at hw
    change (v.χ g : v.S) = 1
    simpa only [hw,mul_one] using h.symm

end DimensionGrowth.Fourier
