/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPadicStalkContinuity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepresentation

/-! The arithmetic action on a rational stalk is continuous in every
coefficient basis after restriction of scalars. Its matrix entries are
computed from integral orbit maps after clearing one denominator. -/
public noncomputable section
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "O" => ℤ_[ℓ]
local notation "K" => ℚ_[ℓ]
local notation "S₀" => nonZeroDivisors ℤ_[ℓ]
variable {M V Γ : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    [AddCommGroup V] [Module ℤ_[ℓ] V] [Module ℚ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[ℓ] M]
    [TopologicalSpace Γ] (f : M →ₗ[ℤ_[ℓ]] V) [IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) f]
    (u : Γ → M →ₗ[ℤ_[ℓ]] M) (orbit : ∀ x : M, Continuous (fun g ↦ u g x))

include orbit in
/-- Every rational coordinate of every orbit is continuous, without
choosing a topology on the finite-dimensional rational stalk. -/
theorem rationalStalk_continuousOrbitCoordinate [Module.Finite (K) V]
    (w : Γ → V →ₗ[(K)] V) (comm : ∀ g x, w g (f x) = f (u g x))
    (a : V →ₗ[(K)] (K)) (y : V) : Continuous (fun g ↦ a (w g y)) := by
  let e := (Module.finBasis (K) V).equivFun
  let q := (e.restrictScalars (O)).toLinearMap.comp f
  have : IsLocalizedModule (S₀) q := IsLocalizedModule.of_linearEquiv (S₀) f (e.restrictScalars (O))
  let : ContinuousSMul (O) (K) := ⟨(continuous_subtypeVal.comp continuous_fst).mul continuous_snd⟩
  have c := finiteRationalStalk_continuous q
  let coord := a.comp e.symm.toLinearMap
  have ca : Continuous coord := coord.continuous_of_finiteDimensional
  obtain ⟨⟨m,s⟩,hm⟩ := IsLocalizedModule.surj (S₀) f y
  let t := algebraMap (O) (K) s.val
  have nz : t ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (O) (K))).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  have h : t • y = f m := by simpa only [t,algebraMap_smul,Submonoid.smul_def] using hm
  have eq (g : Γ) : a (w g y) = t⁻¹ * coord (q (u g m)) := by
    have h' := congrArg (fun v ↦ a (w g v)) h
    simp only [map_smul,comm,smul_eq_mul] at h'
    change _ = t⁻¹ * a (e.symm (e (f (u g m))))
    rw [e.symm_apply_apply,←h',←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  exact (continuous_const.mul (ca.comp (c.comp (orbit m)))).congr (fun g ↦ (eq g).symm)

variable {E : Type*} [Field E] [Algebra ℚ_[ℓ] E] [Module E V] [IsScalarTower ℚ_[ℓ] E V]
    {r d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E) (v : Module.Basis (Fin r) E V)
    [Group Γ] [IsTopologicalGroup Γ] (ρ : Γ →* Module.End E V)
local notation "mat" v:arg ρ:arg => ((LinearMap.toMatrixAlgEquiv v).toMonoidHom.comp ρ).toHomUnits
include orbit in
/-- Continuity of the actual coefficient matrices with the topology used
by the character-field highest-weight piece. -/
theorem rationalStalk_continuousRestriction (comm : ∀ g x, ρ g (f x) = f (u g x)) :
    Continuous (restrictScalarsRep b (mat v ρ)) := by
  have : Module.Finite (K) E := Module.Finite.of_basis b
  have : Module.Finite E V := Module.Finite.of_basis v
  have : Module.Finite (K) V := Module.Finite.trans E V
  apply continuous_restrictScalarsRep
  apply continuous_matrix
  intro i j
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [restrictScalarsMatrix_apply]
  let a := (b.coord k).comp ((v.coord i).restrictScalars (K))
  have c := rationalStalk_continuousOrbitCoordinate f u orbit (fun g ↦ (ρ g).restrictScalars (K)) comm a (b l • v j)
  convert c using 1
  funext g
  change Algebra.leftMulMatrix b (LinearMap.toMatrix v v (ρ g) i j) k l =
    b.repr ((v.repr ((ρ g) (b l • v j))) i) k
  rw [Algebra.leftMulMatrix_eq_repr_mul,LinearMap.toMatrix_apply,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]

end DimensionGrowth
