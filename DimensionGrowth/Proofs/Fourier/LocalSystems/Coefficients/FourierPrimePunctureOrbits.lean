/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A primitive deck weight in the functions on a finite boundary has one
coordinate on every moving prime cycle and vanishes at the fixed punctures. -/
public noncomputable section
open Module Equiv Function
open scoped Classical
namespace DimensionGrowth.Fourier
variable {I S : Type*} [Finite I] [Field S] (τ : Perm I)
local notation "Q" => Quotient (Equiv.Perm.SameCycle.setoid τ)
local notation "q" => Quotient.mk (Equiv.Perm.SameCycle.setoid τ)

/-- Non-singleton orbits of the actual permutation on the punctures. -/
abbrev MovingPunctureOrbits := {c : Q // τ c.out ≠ c.out}
local notation "J" => MovingPunctureOrbits τ
local notation "A" => LinearMap.funLeft S S (τ : I → I)
variable {p : ℕ} [hp : Fact p.Prime] (period : τ^p = 1) {μ : S} (root : μ^p = 1) (non : μ ≠ 1)

omit [Finite I] in
private theorem orbitClass_pow (i : I) (n : ℕ) : q ((τ^n) i) = q i :=
  Quotient.sound (Equiv.Perm.SameCycle.rfl.pow_left)
omit [Finite I] in
private theorem boundaryEigen_pow (v : End.eigenspace (A) μ) (n : ℕ) (i : I) :
    v.val ((τ^n) i) = μ^n * v.val i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' τ,Equiv.Perm.mul_apply]
    have e := congrFun (End.mem_eigenspace_iff.mp v.property) ((τ^n) i)
    change v.val (τ _) = μ * v.val _ at e
    rw [e,ih,pow_succ' μ,mul_assoc]

include period root non in
/-- Evaluate on one representative of each moving orbit. The inverse
propagates its value around that orbit using the chosen nontrivial weight. -/
def primeBoundaryEigenCoordinates : (End.eigenspace (A) μ) ≃ₗ[S] (J → S) := by
  classical
  let ev : End.eigenspace (A) μ →ₗ[S] (J → S) :=
    { toFun := fun v c ↦ v.val c.val.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective ev
  constructor
  · apply (injective_iff_map_eq_zero ev).mpr
    intro v hv
    apply Subtype.ext
    funext i
    let c : Q := q i
    have same : τ.SameCycle c.out i := Quotient.exact c.out_eq
    obtain ⟨n,hn⟩ := same.exists_nat_pow_eq
    have zero : v.val c.out = 0 := by
      by_cases h : τ c.out = c.out
      · have atRep := congrFun (End.mem_eigenspace_iff.mp v.property) c.out
        change v.val (τ c.out) = μ * v.val c.out at atRep
        rw [h] at atRep
        by_contra nz
        exact non ((mul_eq_right₀ nz).mp atRep.symm)
      · exact congrFun hv (⟨c,h⟩ : J)
    rw [←hn,boundaryEigen_pow τ,zero,mul_zero]
    rfl
  · intro w
    let seed (i : I) : S := if h : τ (q i).out ≠ (q i).out then
      if i = (q i).out then w ⟨q i,h⟩ else 0 else 0
    have nz : μ ≠ 0 := fun h ↦ by simp [h,hp.out.ne_zero] at root
    let v (i : I) := ∑ t ∈ Finset.range p, (μ⁻¹)^t * seed ((τ^t) i)
    have weight (i : I) : v (τ i) = μ * v i := by
      let a (t : ℕ) := (μ⁻¹)^t * seed ((τ^t) i)
      have shift (t : ℕ) : μ⁻¹^t * seed ((τ^t) (τ i)) = μ * a (t+1) := by
        dsimp only [a]
        rw [pow_succ τ,Equiv.Perm.mul_apply,pow_succ' μ⁻¹,←mul_assoc,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
      have wrap : a p = a 0 := by simp [a,period,inv_pow,root]
      have rotate : ∑ t ∈ Finset.range p, a (t+1) = ∑ t ∈ Finset.range p, a t := by
        have sh := Finset.sum_range_succ' a p
        rw [Finset.sum_range_succ,wrap] at sh
        exact add_right_cancel sh.symm
      change (∑ t ∈ Finset.range p, μ⁻¹^t * seed ((τ^t) (τ i))) = _
      simp_rw [shift]
      rw [←Finset.mul_sum,rotate]
    refine ⟨⟨v,End.mem_eigenspace_iff.mpr (funext weight)⟩,?_⟩
    funext c
    change v c.val.out = w c
    let i := c.val.out
    have base : q i = c.val := c.val.out_eq
    have per : IsPeriodicPt τ p i := by
      change (τ : I → I)^[p] i = i
      rw [←Equiv.Perm.coe_pow,period]; rfl
    have minimal : minimalPeriod τ i = p := minimalPeriod_eq_prime per c.prop
    have atBase : seed i = w c := by
      dsimp only [seed]
      simp only [base,i,ite_true]
      rw [dite_eq_left c.property]
    change (∑ t ∈ Finset.range p, μ⁻¹^t * seed ((τ^t) i)) = _
    rw [Finset.sum_eq_single 0]
    · simpa using atBase
    · intro t ht diff
      have lt := Finset.mem_range.mp ht
      have moved : (τ^t) i ≠ i := by
        intro eq
        have eq' : IsPeriodicPt τ t i := by simpa only [IsPeriodicPt,IsFixedPt,←Equiv.Perm.coe_pow] using eq
        have dv := eq'.minimalPeriod_dvd
        rw [minimal] at dv
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero diff) lt) dv
      have seed0 : seed ((τ^t) i) = 0 := by
        dsimp only [seed]
        rw [orbitClass_pow τ i t,base]
        simp [c.property,show (τ^t) i ≠ c.val.out from moved]
      rw [seed0,mul_zero]
    · simp [hp.out.pos]

include period root non in
theorem primeBoundaryEigen_finrank :
    finrank S (End.eigenspace (A) μ) = Nat.card (MovingPunctureOrbits τ) := by
  classical
  let := Fintype.ofFinite (J)
  rw [(primeBoundaryEigenCoordinates τ period root non).finrank_eq,finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
end DimensionGrowth.Fourier
