/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueExtensions
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedPowerRadius

/-! A point of arbitrary positive top-weight multiplicity in a genuine
residue spectrum forces the pointwise exponent in the nine-variable fourth-moment argument. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne EllipticArtinSchreier
set_option autoImplicit false
variable {k : Type} [Field k] [Fintype k] {p n : ℕ} {A : Phase k p n} {ψ : AddChar k ℂ}
    {z : Vec (Alg k) p} {seed : EtaleData} {ι : Coeff →+* ℂ}
local notation "Q" => residueSize (parameterResidueField z)

/-- Any root of weight i in the last surviving degree costs exponent 2i
in the fourth moment. This uses all positive powers of the same Frobenius
and includes repeated roots and cancellation in individual traces. -/
theorem compactFibreSpectrum_fourthMoment_exponent (M : CompactFibreSpectrum seed ι A ψ z)
    {i : ℕ} (hi : i ≤ 2*n) (cut : ∀ j > i, ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z j = 0)
    {α : ℂ} (mem : α ∈ M.roots i) (weight : ‖α‖ = Q ^ ((i:ℝ)/2))
    {V : Set (Vec (Alg k) p)} (on : z ∈ V) {a : ℤ}
    (moment : ∃ C : ℝ, ∀ E : TopWeightExtension k,
      ∑ x : Vec E.carrier p, V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ x‖^4)
        (extendVec E.embedding.toRingHom x) ≤ C*residueSize E.carrier^a) : 2*(i:ℤ) ≤ a := by
  have hQ : 1 < Q := by
    change 1 < ((Fintype.card (parameterResidueField z) : ℕ) : ℝ)
    exact_mod_cast Fintype.one_lt_card (α:=parameterResidueField z)
  have hpos := zero_lt_one.trans hQ
  have only (j : ℕ) (_ : j ≤ 2*n) (h : α ∈ M.roots j) : j = i := by
    have upper : j ≤ i := by
      by_contra! gt
      rw [Multiset.card_eq_zero.mp ((M.card j).trans (cut j gt))] at h
      exact Multiset.notMem_zero _ h
    obtain ⟨w,le,eq⟩ := M.weight j α h
    have ex := (Real.strictMono_rpow_of_base_gt_one hQ).injective (eq.symm.trans weight)
    have ew : (w:ℝ) = (i:ℝ) := by linarith
    have : w = (i:ℤ) := by exact_mod_cast ew
    omega
  obtain ⟨C,bd⟩ := moment
  let R := Q ^ ((a:ℝ)/4)
  have rp : 0 < R := Real.rpow_pos_of_pos hpos _
  let D := max 1 C
  have d1 : 1 ≤ D := le_max_left ..
  have dp : 0 < D := zero_lt_one.trans_le d1
  have growth (m : ℕ) (hm : 1 ≤ m) : ‖alternatingRootPowers n m M.roots‖ ≤ D * R^m := by
    obtain ⟨E,x,above,degree,card⟩ := topWeightExtension_of_residueDegree z m hm
    let term (y : Vec E.carrier p) := V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ y‖^4)
      (extendVec E.embedding.toRingHom y)
    have pos (y : Vec E.carrier p) : 0 ≤ term y := Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have atom := (Finset.single_le_sum (f:=term) (fun y _ ↦ pos y) (Finset.mem_univ x)).trans (bd E)
    change V.indicator _ _ ≤ _ at atom
    rw [Set.indicator_of_mem (above ▸ on),M.trace E.carrier E.embedding x above,degree,card] at atom
    have powers : (R^m)^4 = (Q^m)^a := by
      rw [← pow_mul,← Real.rpow_mul_natCast hpos.le]
      rw [←Real.rpow_intCast,←Real.rpow_natCast_mul hpos.le]
      congr 1
      push_cast
      ring
    have d4 : C ≤ D^4 := (le_max_right 1 C).trans (le_self_pow₀ d1 (by decide : 4 ≠ 0))
    apply le_of_not_gt
    intro bad
    have big := pow_lt_pow_left₀ bad (mul_nonneg dp.le (pow_nonneg rp.le m)) (by decide : 4 ≠ 0)
    rw [mul_pow,powers] at big
    exact (lt_of_lt_of_le big atom).not_ge (mul_le_mul_of_nonneg_right d4 (zpow_nonneg (pow_nonneg hpos.le _) _))
  have bound := alternatingRootPowers_isolatedRadius n i hi M.roots α mem only rp dp.le 1 growth
  rw [weight] at bound
  have small := (Real.strictMono_rpow_of_base_gt_one hQ).le_iff_le.mp bound
  have ineq : (2:ℝ) * i ≤ a := by linarith
  exact_mod_cast ineq

end DimensionGrowth
