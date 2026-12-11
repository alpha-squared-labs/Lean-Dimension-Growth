/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.TruncatedPlaneLocalRing
import Mathlib.Tactic

/-! The multiplicity-dependent length of a hypersurface truncated at a
rational residue point. This is the local rank needed by the degree-
uniform interpolation determinant. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

/-- Bounds the sum of consecutive homogeneous pieces by the largest
piece times the number of summands. -/
private theorem chooseInterval_bound (v h n : ℕ) :
    (v+h).choose (n+1) ≤ v.choose (n+1)+h*(v+h-1).choose n := by
  induction h with
  | zero => simp
  | succ h ih =>
    have mono := Nat.mul_le_mul_left h (Nat.choose_le_choose n (Nat.sub_le (v+h) 1))
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.succ_sub_one,Nat.succ_mul]
    simp only [Nat.succ_eq_add_one]
    omega

/-- In n+1 affine variables a hypersurface of multiplicity m has
jet length at most m times the number of monomials of degree ≤t in
n variables. This holds over every residue field. -/
theorem hypersurface_localJetLength {n : ℕ} (F : Poly k (n+1)) (m t : ℕ)
    (order : F∈idealOfVars (Fin (n+1)) k^m) (exactOrder : F∉idealOfVars (Fin (n+1)) k^(m+1)) :
    let J := idealOfVars (Fin (n+1)) k^(t+1) ⊔ Ideal.span {F}
    Module.Finite k (Poly k (n+1) ⧸ J) ∧ finrank k (Poly k (n+1) ⧸ J) ≤ m*(t+n).choose n := by
  intro J
  let I := idealOfVars (Fin (n+1)) k^(t+1)
  let V := Poly k (n+1) ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  let θ : V →ₐ[k] (Poly k (n+1) ⧸ J) := Ideal.Quotient.factorₐ k le_sup_left
  have surj : Function.Surjective θ := by
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨π f,rfl⟩
  let E := truncatedPolynomialEquiv k (n+1) t
  let _ : Module.Finite k V := Module.Finite.of_surjective E.toLinearMap E.surjective
  let _ : Module.Finite k (Poly k (n+1) ⧸ J) := Module.Finite.of_surjective θ.toLinearMap surj
  have dim (u : ℕ) : finrank k (restrictTotalDegree (Fin (n+1)) k u) = (u+(n+1)).choose (n+1) := by
    simpa only [Fintype.card_fin] using TauCeti.finrank_restrictTotalDegree (Fin (n+1)) k u
  have dv : finrank k V = (t+(n+1)).choose (n+1) := E.finrank_eq.symm.trans (dim t)
  refine ⟨inferInstance,?_⟩
  by_cases within : m≤t
  swap
  · have high := LinearMap.finrank_le_finrank_of_surjective (f:=θ.toLinearMap) surj
    change finrank k (Poly k (n+1) ⧸ J) ≤ finrank k V at high
    rw [dv] at high
    have count := chooseInterval_bound n (t+1) n
    rw [Nat.choose_succ_self,zero_add,show n+(t+1)-1=t+n by omega,show n+(t+1)=t+(n+1) by omega] at count
    exact high.trans (count.trans (Nat.mul_le_mul_right _ (by omega)))
  let H := restrictTotalDegree (Fin (n+1)) k (t-m)
  let M : H →ₗ[k] V := π.toLinearMap.comp ((LinearMap.mulLeft k F).comp H.subtype)
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro f hf
    change f=0
    by_contra nz
    have nf : f.val ≠ 0 := fun z ↦ nz (Subtype.ext z)
    have degree := (mem_restrictTotalDegree ..).mp f.property
    exact variableOrder_mul_detect order exactOrder nf (by omega) (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk I (F*f.val)=0 from hf))
  have subset : LinearMap.range M ≤ LinearMap.ker θ.toLinearMap := by
    rintro _ ⟨f,rfl⟩
    change Ideal.Quotient.mk J (F*f.val)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right _
      ((le_sup_right : Ideal.span {F}≤J) (Ideal.mem_span_singleton_self _)))
  have cmp := Submodule.finrank_mono subset
  rw [LinearMap.finrank_range_of_inj inj,show finrank k H=(t-m+(n+1)).choose (n+1) from dim _] at cmp
  have rank := θ.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,dv] at rank
  have count := chooseInterval_bound (t-m+(n+1)) m n
  rw [show t-m+(n+1)+m-1=t+n by omega,show t-m+(n+1)+m=t+(n+1) by omega] at count
  omega

/-- If the translated residue equation has multiplicity μ, then its
truncation modulo the (t+1)-st power of the point ideal has at most
μ(t+1) independent coefficients over the residue field. No smoothness,
separability or restriction on the residue characteristic is required. -/
theorem planeCurve_localJetLength (F : Poly k 2) (m t : ℕ)
    (order : F∈idealOfVars (Fin 2) k^m) (exactOrder : F∉idealOfVars (Fin 2) k^(m+1)) :
    let J := idealOfVars (Fin 2) k^(t+1) ⊔ Ideal.span {F}
    Module.Finite k (Poly k 2 ⧸ J) ∧ finrank k (Poly k 2 ⧸ J) ≤ m*(t+1) := by
  simpa only [Nat.choose_one_right] using hypersurface_localJetLength (n:=1) F m t order exactOrder

end DimensionGrowth
