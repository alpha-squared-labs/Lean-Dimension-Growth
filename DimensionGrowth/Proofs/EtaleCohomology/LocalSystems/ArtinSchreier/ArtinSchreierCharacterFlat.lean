/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! The specialization of the integral additive group ring at the chosen
two-adic lift is flat. After the scalar extension from the two-adic integers
to the algebraic closure of their fraction field, Maschke's theorem makes
the group ring semisimple. The character module is therefore projective
over that ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct nonZeroDivisors
namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
open EllipticArtinSchreier

variable (k : Type) [Field k] [Fintype k]

omit [Fintype k] in
theorem changeToCoeff_flat : (change k (algebraMap ℤ_[2] Coeff)).Flat := by
  let : Module.Flat ℤ_[2] ℚ_[2] := IsLocalization.flat ℚ_[2] ℤ_[2]⁰
  let : Module.Flat ℤ_[2] Coeff := Module.Flat.trans ℤ_[2] ℚ_[2] Coeff
  let T := Integral k ⊗[ℤ_[2]] Coeff
  let f : Integral k →+* T := algebraMap (Integral k) T
  let e := (Algebra.TensorProduct.comm ℤ_[2] (Integral k) Coeff).toRingEquiv.trans
    (MonoidAlgebra.scalarTensorEquiv ℤ_[2] Coeff (M := Multiplicative k)).toRingEquiv
  have flat : f.Flat := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (Integral k) T)
  have eq : e.toRingHom.comp f = change k (algebraMap ℤ_[2] Coeff) := by
    apply RingHom.ext
    intro x
    change MonoidAlgebra.scalarTensorEquiv ℤ_[2] Coeff ((1:Coeff) ⊗ₜ[ℤ_[2]] x) = _
    rw [MonoidAlgebra.scalarTensorEquiv_tmul, one_smul]
    rfl
  exact eq ▸ flat.comp (RingHom.Flat.of_bijective e.bijective)

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

/-- Flatness for the very ring homomorphism used in the character
specialization, without any restriction on the chosen character. -/
theorem specialize_flat : (specialize k ι ψ).Flat := by
  let χ := (twoAdicLift ι ψ).toMonoidHom
  let e : Ring k Coeff →+* Coeff := (MonoidAlgebra.lift Coeff Coeff (Multiplicative k) χ).toRingHom
  have charFlat : e.Flat := by
    let := e.toAlgebra
    let : NeZero (Nat.card (Multiplicative k) : Coeff) :=
      ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    let : Module.Projective (Ring k Coeff) Coeff :=
      Module.projective_of_isSemisimpleRing (Ring k Coeff) Coeff
    exact (inferInstance : Module.Flat (Ring k Coeff) Coeff)
  have eq : e.comp (change k (algebraMap ℤ_[2] Coeff)) = specialize k ι ψ := by
    apply MonoidAlgebra.ringHom_ext <;> intro x <;>
      simp [e, χ, change, specialize, MonoidAlgebra.lift_single, Algebra.smul_def]
  exact eq ▸ (changeToCoeff_flat k).comp charFlat

local notation "sp" => specialize k ι ψ
set_option quotPrecheck false in
local notation "E" => ModuleCat.extendScalars.{0,0,0} (sp)

/-- This is the scalar-extension functor used in the specialized compact
cohomology. It preserves kernels and finite limits. -/
instance specialize_preservesFiniteLimits : PreservesFiniteLimits (E) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (specialize_flat k ι ψ)

theorem specialize_map_injective {M N : ModuleCat.{0} (Integral k)} (f : M ⟶ N)
    (hf : Function.Injective f) : Function.Injective ((E).map f) := by
  have : Mono f := (ModuleCat.mono_iff_injective f).2 hf
  exact (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono ((E).map f))

theorem specialize_map_exact (C : ShortComplex (ModuleCat.{0} (Integral k))) (hC : C.Exact) :
    (C.map (E)).Exact := hC.map (E)

theorem specialize_map_shortExact (C : ShortComplex (ModuleCat.{0} (Integral k))) (hC : C.ShortExact) :
    (C.map (E)).ShortExact := hC.map_of_exact (E)

local notation "Λ" => Integral k

/-- A collection of integral linear forms detected on a finite basis vanishes
as a specialized module if the prescribed character kills all its values.
The proof tensors an injection into a finite power of the group ring. -/
theorem specialize_zero_of_dual_coordinates {A V I : Type} [AddCommGroup A] [Module (Integral k) A]
    [AddCommGroup V] [Module (Integral k) V] [Fintype I] (basis : Module.Basis I Λ V)
    (ev : A →ₗ[Λ] (V →ₗ[Λ] Λ)) (detect : Function.Injective ev)
    (vanish : ∀ a v, sp (ev a v) = 0) : IsZero ((E).obj (ModuleCat.of Λ A)) := by
  let := (sp).toAlgebra
  let L := (ModuleCat.restrictScalars.{0} (sp)).obj (ModuleCat.of Coeff Coeff)
  let unit : L := (1 : Coeff)
  let : IsScalarTower Λ Coeff L := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let coords : A →ₗ[Λ] (I → Λ) := (basis.constr Λ).symm.toLinearMap.comp ev
  let f := ModuleCat.ofHom (X := ModuleCat.of Λ A) (Y := ModuleCat.of Λ (I → Λ)) coords
  have inj := specialize_map_injective k ι ψ f ((basis.constr Λ).symm.injective.comp detect)
  have zeroMap : (E).map f = 0 := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    change unit ⊗ₜ[Λ] (coords a) = 0
    let c := TensorProduct.piScalarRight Λ Coeff L I
    apply c.injective
    rw [c.map_zero, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    funext i
    change sp (ev a (basis i)) * 1 = 0
    rw [vanish, zero_mul]
  have : Subsingleton ((E).obj (ModuleCat.of Λ A)) :=
    ⟨fun a b ↦ inj ((ConcreteCategory.congr_hom zeroMap a).trans (ConcreteCategory.congr_hom zeroMap b).symm)⟩
  exact ModuleCat.isZero_of_subsingleton _

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
