/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseOrbitTorsion
import Mathlib.Tactic

/-! The residue of the orbit sum determines the exponent of the chosen
primitive p-th root in the Artin–Hasse orbit product. -/
@[expose] public noncomputable section
open Finset IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private theorem linearProduct {I K : Type} [NormedField K] [IsUltrametricDist K]
    (s : Finset I) (v b : I → K) (r : ℝ) (pos : 0≤r) (small : r≤1)
    (bv : ∀ i,‖b i‖≤r) (lin : ∀ i,‖v i-(1+b i)‖≤r^2) :
    ‖(∏ i ∈ s,v i)-(1+∑ i ∈ s,b i)‖≤r^2 := by
  classical
  have sq : r^2≤r := by nlinarith
  have vs (i : I) : ‖v i-1‖≤r := by
    rw [show v i-1=(v i-(1+b i))+b i by ring]
    exact (norm_add_le_max ..).trans (max_le ((lin i).trans sq) (bv i))
  have vunit (i : I) : ‖v i‖≤1 := by
    calc
      _ = ‖(v i-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖v i-1‖ ‖(1:K)‖ := norm_add_le_max ..
      _ ≤ 1 := max_le ((vs i).trans small) (by simp)
  induction s using Finset.induction_on with
  | empty => simpa using sq_nonneg r
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    let B := ∑ j ∈ s,b j
    let V := ∏ j ∈ s,v j
    have bs : ‖B‖≤r := norm_sum_le_of_forall_le_of_nonneg pos (fun j _ ↦ bv j)
    change ‖v i*V-(1+(b i+B))‖≤r^2
    rw [show v i*V-(1+(b i+B))=v i*(V-(1+B)) + ((v i-(1+b i))+(v i-1)*B) by ring]
    apply (norm_add_le_max ..).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (vunit i)).trans ih
    · apply (norm_add_le_max ..).trans
      rw [norm_mul,pow_two]
      exact max_le (by simpa [pow_two] using lin i) (mul_le_mul (vs i) bs (norm_nonneg _) pos)

theorem artinHasseValue_orbit_linear {I : Type} [Fintype I] (p : ℕ) [Fact p.Prime]
    (u : I → PadicComplex p) (unit : ∀ i,‖u i‖≤1) (γ : PadicComplex p) (small : ‖γ‖<1) :
    ‖(∏ i,artinHasseValue p (γ*u i))-(1+γ*∑ i,u i)‖≤‖γ‖^2 := by
  rw [mul_sum]
  have small' (i : I) : ‖γ*u i‖≤‖γ‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (unit i)
  apply linearProduct univ _ _ _ (norm_nonneg _) small.le small'
  intro i
  exact (artinHasseValue_linear_error p _ ((small' i).trans_lt small)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (small' i) 2)

/-- The exponent j below p of the orbit product is the unique residue
class of the sum of the lifted Frobenius conjugates. -/
theorem artinHasseValue_orbit_trace {I : Type} [Fintype I] (p : ℕ) [Fact p.Prime]
    (u : I → PadicComplex p) (unit : ∀ i,‖u i‖≤1) (σ : Equiv.Perm I) (cyc : ∀ i,u (σ i)=u i^p)
    (γ ζ : PadicComplex p) (prim : IsPrimitiveRoot ζ p) (small : ‖γ‖<1)
    (val : artinHasseValue p γ=ζ) :
    ∃ j : ℕ,j<p ∧ (∏ i,artinHasseValue p (γ*u i))=ζ^j ∧ ‖(∑ i,u i)-(j:PadicComplex p)‖<1 := by
  have root := artinHasseValue_orbit_pow p u unit σ cyc γ small p (val ▸ prim.pow_eq_one)
  obtain ⟨j,hj,eq⟩ := prim.eq_pow_of_pow_eq_one root
  refine ⟨j,hj,eq.symm,?_⟩
  have dist := artinHasseValue_orbit_linear p u unit γ small
  have zj := artinHasseValue_orbit_linear (I:=Fin j) p (fun _ ↦ (1:PadicComplex p)) (by simp) γ small
  simp only [mul_one,val,prod_const,card_univ,Fintype.card_fin,sum_const,nsmul_one] at zj
  rw [←eq] at dist
  have sub : ‖γ*((∑ i,u i)-(j:PadicComplex p))‖≤‖γ‖^2 := by
    rw [show γ*((∑ i,u i)-(j:PadicComplex p))= -(ζ^j-(1+γ*∑ i,u i))+(ζ^j-(1+γ*(j:PadicComplex p))) by ring]
    apply (norm_add_le_max ..).trans
    rw [norm_neg]
    exact max_le dist zj
  have nonzero : γ≠0 := by
    rintro rfl
    have zer : artinHasseValue p 0=1 := by
      simpa using artinHasseValue_linear_tail p (0:PadicComplex p) (by simp)
    exact prim.ne_one (Fact.out : p.Prime).one_lt (val.symm.trans zer)
  rw [norm_mul,pow_two] at sub
  exact (le_of_mul_le_mul_left sub (norm_pos_iff.mpr nonzero)).trans_lt small

end DimensionGrowth.BettiPhaseGraph
