/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkIteratedSplitting
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFrobeniusIteration
import Mathlib.Tactic

/-! Periodicity of base-field Teichmüller coefficients identifies the
splitting product over an extension with iterates of the base operator. -/
@[expose] public noncomputable section
open Finset MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J] (p : ℕ) [Fact p.Prime]

omit [Fintype J] in
private theorem factor_off {B : ℕ → PadicComplex p} {a : PadicComplex p} {w t : J →₀ ℕ}
    (off : ¬∃ m : ℕ,m • w=t) : coeff t (dworkMonomialFactor B a w)=0 := by
  change (if h : ∃ n : ℕ,n • w=t then _ else 0)=0
  simp [off]

theorem dworkAnalyticFactor_expand (γ a : PadicComplex p) (w : J →₀ ℕ) (N : ℕ) (pos : N≠0) :
    expand N pos (dworkAnalyticFactor p γ a w)=dworkAnalyticFactor p γ a (N • w) := by
  classical
  by_cases zero : w=0
  · simp [zero,dworkAnalyticFactor,expand_C]
  have non : N • w≠0 := fun h ↦ zero ((nsmul_right_inj pos).mp (h.trans (smul_zero N).symm))
  simp only [dworkAnalyticFactor,ite_eq_right zero,ite_eq_right non]
  ext t
  by_cases hit : ∃ m : ℕ,m • (N • w)=t
  · obtain ⟨m,rfl⟩ := hit
    rw [dworkMonomialFactor_coeff _ _ non,smul_comm m N w,coeff_expand_smul,dworkMonomialFactor_coeff _ _ zero]
  · rw [factor_off p hit]
    by_contra live
    obtain ⟨b,hb,rfl⟩ := support_expand_subset N pos _ (show t∈(expand N pos _).support from live)
    have inside : ∃ m : ℕ,m • w=b := by
      by_contra no
      change (dworkMonomialFactor (fun n ↦ PowerSeries.coeff n (artinHasseSplitting p γ)) a w) b≠0 at hb
      exact hb (by simpa only [coeff_apply] using (factor_off p (B:=fun n ↦ PowerSeries.coeff n
        (artinHasseSplitting p γ)) (a:=a) no))
    obtain ⟨m,rfl⟩ := inside
    exact hit ⟨m,smul_comm m N w⟩

omit [Fintype J] in
private theorem orbit_range (γ : PadicComplex p) (c : (J →₀ ℕ) → PadicComplex p) (s : Finset (J →₀ ℕ)) (e : ℕ) :
    dworkOrbitProduct p γ c s e=∏ i∈range e,∏ w∈s,dworkAnalyticFactor p γ (c w^(p^i)) ((p^i) • w) := by
  rw [dworkOrbitProduct,prod_comm]
  exact (prod_range (fun i ↦ ∏ w∈s,dworkAnalyticFactor p γ (c w^(p^i)) ((p^i) • w))).symm

theorem dworkOrbitProduct_iterate (γ : PadicComplex p) (c : (J →₀ ℕ) → PadicComplex p)
    (s : Finset (J →₀ ℕ)) (a : ℕ) (fixed : ∀ w,c w^(p^a)=c w) (m : ℕ) :
    dworkOrbitProduct p γ c s (a*m)=dworkFrobeniusProduct (p^a) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (dworkOrbitProduct p γ c s a) m := by
  let q := p^a
  have cycle (w) (n : ℕ) : c w^(q^n)=c w := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,fixed]
  induction m with
  | zero => simp [dworkFrobeniusProduct,dworkOrbitProduct]
  | succ m ih =>
    rw [Nat.mul_succ,orbit_range,prod_range_add,←orbit_range,ih]
    unfold dworkFrobeniusProduct
    rw [prod_range_succ]
    congr 1
    rw [orbit_range,map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_prod]
    apply prod_congr rfl
    intro w _
    rw [dworkAnalyticFactor_expand,pow_add,pow_mul p a m,pow_mul,cycle,mul_smul]

end DimensionGrowth.BettiPhaseGraph
