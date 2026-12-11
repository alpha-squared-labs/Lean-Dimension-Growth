/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalRootExcision

/-! Pulling the punctured relative phase line back by the full additive
torsor preserves a finite étale marked divisor over the same parameter
open. The number of sheets may grow with the field. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] {S : Type} [CommRing S] [Nontrivial S] [Algebra k S]
local notation "q₀" => Fintype.card k
local notation "T" => (Polynomial.X^(q₀)-Polynomial.X : Polynomial S)

/-- The derivative in the additive-cover coordinate is minus one over
every parameter algebra, including algebras with zero divisors. -/
theorem additiveParameter_polynomial : (T).Monic ∧ (T).natDegree = q₀ ∧ (T).derivative = -1 := by
  have small : (Polynomial.X : Polynomial S).degree < (Polynomial.X^(q₀) : Polynomial S).degree := by
    rw [degree_X,degree_X_pow]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card k)
  have cast : (Fintype.card k : S) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap k S) (FiniteField.cast_card_eq_zero k)
  exact ⟨(monic_X_pow _).sub_of_left small,
    natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt small).trans (degree_X_pow _)),
    by simp [derivative_X_pow,cast]⟩

/-- A possibly repeated omitted equation and its monic separable
same-root replacement remain such a pair after the pullback. The actual
marked root algebra upstream is finite free étale of the displayed rank. -/
theorem additiveParameter_finiteEtaleMarks (G q : Polynomial S) (mon : q.Monic) (sep : q.Separable)
    (div : q ∣ G) {n : ℕ} (pow : G ∣ q^n) :
    let b := q.comp (T)
    b.Monic ∧ b.Separable ∧ b.natDegree = q.natDegree*(q₀) ∧ b ∣ G.comp (T) ∧
    G.comp (T) ∣ b^n ∧ Algebra.Etale S (AdjoinRoot b) ∧ Nonempty (Module.Basis (Fin (q.natDegree*(q₀))) S (AdjoinRoot b)) := by
  obtain ⟨tm,td,dt⟩ := additiveParameter_polynomial (S:=S) k
  let φ := compRingHom (T)
  have comp (a : Polynomial S) : φ a = a.comp (T) := rfl
  let b := q.comp (T)
  have bm : b.Monic := mon.comp tm (by rw [td]; exact Fintype.card_ne_zero)
  obtain ⟨a,c,bez⟩ := sep
  have bs : b.Separable := by
    refine ⟨φ a,-φ c,?_⟩
    have h := congrArg φ bez
    simp only [comp,add_comp,mul_comp,one_comp] at h
    change φ a*(q.comp (T)) + -(φ c)*(q.comp (T)).derivative = 1
    rw [derivative_comp,dt]
    simpa only [comp,neg_one_mul,neg_mul_neg] using h
  have degree : b.natDegree = q.natDegree*(q₀) := by
    rw [show b.natDegree = q.natDegree*(T).natDegree from natDegree_comp_eq_of_mul_ne_zero (by simp [mon.leadingCoeff,tm.leadingCoeff]),td]
  refine ⟨bm,bs,degree,_root_.map_dvd φ div,?_,bm.etale_adjoinRoot_iff.mpr bs,
    ⟨(AdjoinRoot.powerBasisAux' bm).reindex (finCongr degree)⟩⟩
  simpa only [comp,pow_comp] using _root_.map_dvd φ pow

end DimensionGrowth.Fourier
