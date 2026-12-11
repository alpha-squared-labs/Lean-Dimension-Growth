/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.MultiplicationMinors
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdeals
import TauCeti.NumberTheory.RamificationInertia.Tower
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic

/-! Bounded translations for affine determinant estimates over a
number field. A single original integer grid point avoids the zero set
in every residue field above one rational prime, including ramified
primes and primes of different residue degrees. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

/-- A polynomial over a domain cuts out at most its degree times a coordinate
hyperplane on a grid with distinct entries, even over a larger coefficient field. -/
theorem injectiveGrid_zeroCount {k : Type} [CommRing k] [IsDomain k] {ι : Type*} [Fintype ι] {n r : ℕ}
    (w : ι → k) (inj : Function.Injective w) (card : Fintype.card ι=r) (pos : 0<r) (G : Poly k (n+1)) (nz : G≠0) :
    (Finset.univ.filter (fun u : Fin (n+1) → ι ↦ eval (w ∘ u) G=0)).card ≤ G.totalDegree*r^n := by
  let V := Finset.univ.image w
  let W := (Fintype.piFinset fun _ : Fin (n+1) ↦ V).filter fun x ↦ eval x G=0
  have size : V.card=r := (Finset.card_image_of_injective _ inj).trans (by simpa using card)
  have le : (Finset.univ.filter (fun u : Fin (n+1) → ι ↦ eval (w ∘ u) G=0)).card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun u ↦ w ∘ u)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (u i))),
        (Finset.mem_filter.mp hu).2⟩
    · intro _ _ _ _ eq
      exact funext fun i ↦ inj (congrFun eq i)
  have bound := schwartz_zippel_totalDegree nz V
  change (W.card:ℚ≥0)/(V.card:ℚ≥0)^(n+1) ≤ (G.totalDegree:ℚ≥0)/V.card at bound
  rw [size] at bound
  have rp : (0:ℚ≥0)<r := by exact_mod_cast pos
  have count : W.card*r≤G.totalDegree*r^(n+1) := by
    exact_mod_cast (div_le_div_iff₀ (pow_pos rp _) rp).mp bound
  exact le.trans (le_of_mul_le_mul_right (count.trans_eq (by rw [pow_succ,mul_assoc])) pos)

/-- If p exceeds the norm of the nonzero coefficient ideal, its
residue fields admit a common nonzero value of Q on the integer grid
from 0 to [K:Q]δ. The grid and its width are independent of Q and p. -/
theorem affineDilation_commonUnitValue (K : Type) [Field K] [NumberField K]
    (n δ p : ℕ) (prime : p.Prime) (Q : Poly (𝓞 K) (n+1)) (degree : Q.totalDegree≤δ)
    (nonzero : 0<(affineCoefficientIdeal Q).absNorm) (content : (affineCoefficientIdeal Q).absNorm<p)
    (large : finrank ℤ (𝓞 K)*δ<p) :
    ∃ u : Fin (n+1) → Fin (finrank ℤ (𝓞 K)*δ+1),
      ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 K),
        eval (fun i ↦ ((u i).val : 𝓞 K)) Q ∉ P := by
  let r := finrank ℤ (𝓞 K)*δ+1
  let J : Ideal ℤ := Ideal.span {(p:ℤ)}
  have jp : J.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr prime.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp prime)
  let _ : J.IsPrime := jp
  let S := (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) J).toFinset
  have size : S.card ≤ finrank ℤ (𝓞 K) := by
    rw [show S.card=(J.primesOver (𝓞 K)).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact TauCeti.RamificationInertia.ncard_primesOver_le_finrank J
  let bad (P : Ideal (𝓞 K)) := Finset.univ.filter fun u : Fin (n+1) → Fin r ↦
    eval (fun i ↦ ((u i).val : 𝓞 K)) Q ∈ P
  have rp : 0<r := Nat.zero_lt_succ _
  have perPrime (P : Ideal (𝓞 K)) (mem : P∈S) : (bad P).card ≤ δ*r^n := by
    have lies := (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) J).mem_toFinset.mp mem
    let _ : P.IsPrime := lies.1
    let _ : P.LiesOver J := lies.2
    have pJ : (p:ℤ)∈J := Ideal.mem_span_singleton_self _
    have pP : (p:𝓞 K)∈P := by
      have hz : (p:ℤ) ∈ P.under ℤ := lies.2.over ▸ pJ
      rw [Ideal.mem_under] at hz
      simpa using hz
    have norm : p ≤ P.absNorm := by
      have power := Ideal.absNorm_pow_inertiaDeg J P
      have jNorm : J.absNorm=p := by simp [J]
      rw [jNorm] at power
      exact (Nat.le_self_pow (P.inertiaDeg_pos ℤ).ne' _).trans_eq power
    let ρ := Ideal.Quotient.mk P
    have nz : map ρ Q≠0 := by
      intro zero
      have incl : affineCoefficientIdeal Q ≤ P := Ideal.span_le.mpr (by
        rintro _ ⟨e,rfl⟩
        apply (Ideal.Quotient.eq_zero_iff_mem).mp
        change ρ (Q.coeff e)=0
        rw [←coeff_map,zero]; rfl)
      exact (not_lt_of_ge (norm.trans (Nat.le_of_dvd nonzero (Ideal.absNorm_dvd_absNorm_of_le incl)))) content
    have char : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero prime).mpr
      (show ((p:ℕ):𝓞 K ⧸ P)=0 by simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr pP))
    let _ : CharP (𝓞 K ⧸ P) p := char
    let w (i : Fin r) := (i.val:𝓞 K ⧸ P)
    have inj : Function.Injective w := fun i j hj ↦ Fin.ext
      ((CharP.natCast_injOn_Iio (𝓞 K ⧸ P) p) (i.isLt.trans_le large) (j.isLt.trans_le large) hj)
    have subset : bad P ⊆ Finset.univ.filter (fun u : Fin (n+1) → Fin r ↦ eval (w ∘ u) (map ρ Q)=0) := by
      intro u hu
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have eq := Ideal.Quotient.eq_zero_iff_mem.mpr (Finset.mem_filter.mp hu).2
      have values : ρ ∘ (fun i ↦ ((u i).val:𝓞 K))=w ∘ u := funext fun i ↦ map_natCast ρ _
      rw [←values,←map_eval]
      exact eq
    have mapped : (map ρ Q).totalDegree ≤ Q.totalDegree := Finset.sup_mono (support_map_subset ρ Q)
    exact ((Finset.card_le_card subset).trans (injectiveGrid_zeroCount w inj (Fintype.card_fin _) rp _ nz)).trans
      (Nat.mul_le_mul_right _ (mapped.trans degree))
  by_contra! none
  have cover : (Finset.univ : Finset (Fin (n+1) → Fin r)) ⊆ S.biUnion bad := by
    intro u _
    obtain ⟨P,pr,van⟩ := none u
    exact Finset.mem_biUnion.mpr ⟨P,(Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) J).mem_toFinset.mpr pr,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,van⟩⟩
  have cap := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum perPrime))
  have num : r^(n+1) ≤ S.card*(δ*r^n) := by simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Finset.sum_const,smul_eq_mul] using cap
  have impossible : r^(n+1) ≤ (finrank ℤ (𝓞 K)*δ)*r^n := num.trans
    ((Nat.mul_le_mul_right _ size).trans_eq (mul_assoc ..).symm)
  rw [pow_succ'] at impossible
  exact (not_lt_of_ge (le_of_mul_le_mul_right impossible (pow_pos rp _))) (Nat.lt_succ_self _)

/-- The common residue condition gives an integral Bézout identity over
the full ring of integers, even when its ideals are nonprincipal. -/
theorem dilation_isCoprime_of_avoids {K : Type} [Field K] [NumberField K] {p : ℕ}
    (prime : p.Prime) (c : 𝓞 K)
    (avoids : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 K), c ∉ P) :
    IsCoprime (p:𝓞 K) c := by
  let _ : Fact p.Prime := ⟨prime⟩
  apply (Ideal.isCoprime_span_singleton_iff _ _).mp
  apply Ideal.coprime_of_no_prime_ge
  intro P inclP inclC primeP
  let _ : P.IsPrime := primeP
  have divides : (p:𝓞 K)∈P := inclP (Ideal.mem_span_singleton_self _)
  have under : Ideal.span {(p:ℤ)} ≤ P.under ℤ := (Ideal.span_singleton_le_iff_mem _).mpr (by
    rw [Ideal.mem_under]
    simpa using divides)
  have same := (Int.ideal_span_isMaximal_of_prime p).eq_of_le (primeP.under ℤ).ne_top under
  exact avoids P ⟨primeP,⟨same⟩⟩ (inclC (Ideal.mem_span_singleton_self _))

end DimensionGrowth
