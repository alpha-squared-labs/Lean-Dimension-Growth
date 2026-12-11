/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionLevelFlatness
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PadicIntegerRingExtensionLattice
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicIntegerRingValuation

/-! The integral dual of a finite extension of coefficient DVRs has one
generator over the larger ring. Multiplication and this generator give
a perfect pairing even when the ordinary trace is not a perfect pairing. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite free extension of domains with principal target has a
multiplicative dual generator if every nonzero target element divides
some nonzero source scalar. -/
theorem exists_integralDualGenerator (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsPrincipalIdealRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (den : ∀ s : S, s ≠ 0 → ∃ r : R, r ≠ 0 ∧ s ∣ algebraMap R S r) :
    ∃ l : S →ₗ[R] R, ∀ f : S →ₗ[R] R, ∃! s : S, ∀ x, l (x*s) = f x := by
  let ρ := algebraMap R S
  let V := (ModuleCat.restrictScalars ρ).obj (ModuleCat.of S S)
  let e : S ≃ₗ[R] V :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ Algebra.smul_def r x }
  let D := V →ₗ[R] R
  let b := (Module.finBasis R S).map e
  have : Module.Finite R D := Module.Finite.of_basis b.dualBasis
  have : IsScalarTower R S D := by
    constructor
    intro r s l
    apply LinearMap.ext
    intro x
    let x₀ : S := x
    change l (x₀ * (r • s)) = r • l (x₀ * s)
    rw [← l.map_smul]
    change l _ = l (ρ r * (x₀ * s))
    rw [Algebra.smul_def,mul_left_comm]
  have : Module.Finite S D := Module.Finite.of_restrictScalars_finite R S D
  have : Module.IsTorsionFree S D := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro s f h
    by_cases hs : s = 0
    · exact Or.inl hs
    right
    obtain ⟨r,hr,z,hz⟩ := den s hs
    apply LinearMap.ext
    intro x
    let x₀ : S := x
    have zero : f ((x₀*z)*s) = 0 := congrArg (fun g : D ↦ g (x₀*z)) h
    have hmul : r • x = (show V from (x₀*z)*s) := by
      change ρ r * x₀ = _
      rw [hz]
      ac_rfl
    have killed : r * f x = 0 := (f.map_smul r x).symm.trans ((congrArg f hmul).trans zero)
    exact (mul_eq_zero.mp killed).resolve_left hr
  have rank : Module.finrank R S = Module.finrank R D :=
    e.finrank_eq.trans b.toDualEquiv.finrank_eq
  have one : Module.finrank S D = 1 := by
    have mul := Module.finrank_mul_finrank R S D
    have pos := (Module.finrank_pos_iff_of_free R S).mpr (inferInstanceAs (Nontrivial S))
    exact Nat.eq_of_mul_eq_mul_left pos (mul.trans (rank.symm.trans (Nat.mul_one _).symm))
  let v := Module.basisUnique Unit one
  let l := v ()
  refine ⟨l.comp e.toLinearMap, fun f ↦ ?_⟩
  let z := f.comp e.symm.toLinearMap
  let s := v.equivFun z ()
  have gen : s • l = z := by simpa only [Finset.univ_unique,Finset.sum_singleton] using v.sum_equivFun z
  refine ⟨s,fun x ↦ congrArg (fun g : D ↦ g (e x)) gen,fun y hy ↦ ?_⟩
  have yy : y • l = z := LinearMap.ext (fun x ↦ hy (e.symm x))
  exact smul_left_injective S (v.ne_zero ()) (yy.trans gen.symm)

attribute [local instance] padicIntAlgebraOfRat
variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
local notation "O" K:arg => integralClosure ℤ_[2] K

/-- One perfect integral pairing on the two original coefficient
integer rings, before reducing to any particular precision. -/
theorem extensionIntegerInclusion_dualGenerator (EF : E ≤ F) :
    letI := (extensionIntegerInclusion EF).toAlgebra
    ∃ l : (O F) →ₗ[O E] (O E), ∀ f : (O F) →ₗ[O E] (O E), ∃! s : O F, ∀ x, l (x*s) = f x := by
  let := (IntermediateField.inclusion EF).toAlgebra
  have : IsScalarTower ℚ_[2] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := (extensionIntegerInclusion EF).toAlgebra
  obtain ⟨free,fin⟩ := free_padicIntegerRing_extension 2 E F
  have : Module.Free (O E) (O F) := free
  have : Module.Finite (O E) (O F) := fin
  apply exists_integralDualGenerator
  intro s hs
  obtain ⟨j,hj⟩ := exists_dvd_natCast_pow_padicIntegerRing 2 hs
  refine ⟨(2 : O E)^j,pow_ne_zero _ (natCast_ne_zero_padicIntegerRing 2),?_⟩
  rw [map_pow,map_ofNat]
  simpa using hj

end DimensionGrowth.Fourier
