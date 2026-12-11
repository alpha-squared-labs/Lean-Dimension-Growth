/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistFiniteCurveProjection
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! A ground-field linear coordinate separates all geometric points over
all but boundedly many rational levels of a finite-fibre curve. The
bound concerns geometric pairs, including pairs of conjugate points. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K] {n : ℕ}

/-- The linear coordinate with weights given by successive powers of t. -/
def curveProjectionValue (t : K) (x : Vec K n) : K := ∑ i,x i*t^i.val

private def encoding (x : Vec K n) : Polynomial K :=
  ∑ i,Polynomial.monomial i.val (x i)

private theorem encoding_eval (x : Vec K n) (t : K) : (encoding x).eval t=curveProjectionValue t x := by
  simp [encoding,curveProjectionValue,Polynomial.eval_finsetSum]

private theorem encoding_coeff (x : Vec K n) (i : Fin n) : (encoding x).coeff i.val=x i := by
  simp [encoding,Polynomial.coeff_monomial,Finsupp.single_apply,Fin.val_inj]

private theorem encoding_degree (x : Vec K n) : (encoding x).natDegree≤n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun j _ ↦ (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt j.isLt)

private theorem collision_count (x y : Vec K n) (ne : x≠y) :
    (univ.filter (fun t : k ↦ curveProjectionValue (algebraMap k K t) x=
      curveProjectionValue (algebraMap k K t) y)).card≤n := by
  let F := encoding x-encoding y
  have nz : F≠0 := by
    intro zero
    have eq := sub_eq_zero.mp zero
    exact ne (funext fun i ↦ (encoding_coeff x i).symm.trans ((congrArg (fun Q : Polynomial K ↦ Q.coeff i.val) eq).trans (encoding_coeff y i)))
  have bounds := F.ncard_rootSet_le K
  apply le_trans _ (bounds.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (encoding_degree x) (encoding_degree y))))
  rw [←Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (algebraMap k K) _ (algebraMap k K).injective.injOn (F.rootSet_finite K)
  intro t ht
  rw [Polynomial.mem_rootSet_of_ne nz]
  change (encoding x-encoding y).eval (algebraMap k K t)=0
  simpa only [Polynomial.eval_sub,encoding_eval,sub_eq_zero] using (mem_filter.mp ht).2

/-- A single original-field coordinate separates each geometric fibre over
a rational base point, with at most n·M² exceptional rational base points
if every fibre has at most M points. -/
theorem curveProjection_exists_separating (fib : k → Finset (Vec K n)) (M : ℕ)
    (size : ∀ y,(fib y).card≤M) :
    ∃ t : k,(univ.filter (fun y : k ↦ ¬Set.InjOn (curveProjectionValue (algebraMap k K t)) (fib y : Set (Vec K n)))).card≤n*M^2 := by
  classical
  let bad (t y : k) := ¬Set.InjOn (curveProjectionValue (algebraMap k K t)) (fib y : Set (Vec K n))
  have over (y : k) : (univ.filter (fun t ↦ bad t y)).card≤n*M^2 := by
    let B (x w : Vec K n) := if x=w then (∅ : Finset k) else
      univ.filter (fun t : k ↦ curveProjectionValue (algebraMap k K t) x=curveProjectionValue (algebraMap k K t) w)
    have cardB (x w) : (B x w).card≤n := by
      by_cases h : x=w
      · simp [B,h]
      simpa only [B,ite_eq_right h] using collision_count (k:=k) x w h
    have cover : univ.filter (fun t ↦ bad t y) ⊆ (fib y).biUnion (fun x ↦ (fib y).biUnion (B x)) := by
      intro t ht
      by_contra miss
      apply (mem_filter.mp ht).2
      intro x hx w hw eq
      by_contra ne
      exact miss (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨w,hw,by simp [B,ne,eq]⟩⟩)
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ x∈fib y,∑ w∈fib y,(B x w).card := sum_le_sum (fun x _ ↦ card_biUnion_le)
      _ ≤ ∑ _ ∈ fib y,∑ _ ∈ fib y,n := sum_le_sum (fun x _ ↦ sum_le_sum (fun w _ ↦ cardB x w))
      _ = (fib y).card*((fib y).card*n) := by simp
      _ ≤ M*(M*n) := Nat.mul_le_mul (size y) (Nat.mul_le_mul_right _ (size y))
      _ = n*M^2 := by ring
  have total : (∑ t,(univ.filter (bad t)).card)≤Fintype.card k*(n*M^2) := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : k,n*M^2 := sum_le_sum (fun y _ ↦ by simpa only [card_filter] using over y)
      _ = _ := by simp
  by_contra! high
  have large := sum_lt_sum_of_nonempty (univ_nonempty (α:=k)) (fun t _ ↦ high t)
  simp only [sum_const,card_univ,nsmul_eq_mul] at large
  exact (not_lt_of_ge total) large

end DimensionGrowth
