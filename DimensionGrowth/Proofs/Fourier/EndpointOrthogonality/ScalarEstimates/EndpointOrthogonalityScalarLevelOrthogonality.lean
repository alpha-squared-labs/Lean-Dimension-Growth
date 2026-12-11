/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPolynomialPhaseExtensionTrace
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Eliminate the one or two original scalar variables over the field
of summation. The missing antidiagonal in the two-scalar chart contributes
the level where the two cubic values coincide. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {L : Type} [Field L] [Fintype L]
local notation "q" => (Fintype.card L : ℂ)

private theorem nonzeroScalar (ψ : AddChar L ℂ) (nt : ψ≠1) (a : L) :
    (∑ b : L, if b≠0 then ψ (b*a) else 0) = (if a=0 then q else 0)-1 := by
  classical
  have shift : ∑ b : L, ψ (b*a) = if a=0 then q else 0 := by
    simpa only [Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one nt)
  have eq (b : L) : (if b≠0 then ψ (b*a) else 0) = ψ (b*a) - (if b=0 then 1 else 0) := by
    by_cases val : b=0 <;> simp [val]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,shift]
  simp

/-- Exact single-scalar orthogonality at a fixed spatial point. -/
theorem singleScalarLevelWeight (ψ : AddChar L ℂ) (nt : ψ≠1) (a c : L) :
    (∑ b : L, ∑ r : L, if scalars false b r then ψ (b*a+r*c) else 0) =
      (if a=0 then q else 0)-1 := by
  classical
  have step (b : L) : (∑ r : L, if scalars false b r then ψ (b*a+r*c) else 0) = if b≠0 then ψ (b*a) else 0 := by
    by_cases z : b=0 <;> simp [scalars,z]
  simp_rw [step,nonzeroScalar ψ nt]

/-- Exact two-scalar orthogonality including both independent nonzero
conditions and the removed antidiagonal b+r=0. -/
theorem doubleScalarLevelWeight (ψ : AddChar L ℂ) (nt : ψ≠1) (a c : L) :
    (∑ b : L, ∑ r : L, if scalars true b r then ψ (b*a+r*c) else 0) =
      (if a=0 ∧ c=0 then q^2 else 0) - (if a=0 then q else 0) -
        (if c=0 then q else 0) - (if a=c then q else 0) + 2 := by
  classical
  let w (x y : L) := if x≠0 then ψ (x*y) else 0
  have step (b r : L) : (if scalars true b r then ψ (b*a+r*c) else 0) =
      w b a*w r c - (if r = -b then w b (a-c) else 0) := by
    by_cases bz : b=0
    · subst b; simp [w,scalars]
    by_cases rz : r=0
    · subst r; simp [w,scalars,bz]
    by_cases neg : r = -b
    · subst r
      have same : b*a+ -(b*c)=b*(a-c) := by ring
      simp [w,scalars,bz,←AddChar.map_add_eq_mul,same]
    · have nz : b+r≠0 := fun e ↦ neg (eq_neg_of_add_eq_zero_right e)
      simp [scalars,w,bz,rz,nz,neg,AddChar.map_add_eq_mul]
  simp_rw [step,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.sum_mul,w,nonzeroScalar ψ nt,sub_eq_zero]
  split_ifs <;> simp_all <;> ring_nf

end DimensionGrowth.EndpointOrthogonality
