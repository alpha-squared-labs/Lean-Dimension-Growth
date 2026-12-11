/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.FrobeniusCoefficientSections
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A low-degree equation for all high-multiplicity residue points.
Over a finite field, arbitrarily large powers of its cardinality are
Frobenius powers that fix every coefficient. Passing to a power of the
given polynomial lets the degree estimate use the full multiplicity. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- If a translate has order exceeding n(Q−1), every Frobenius
coefficient section vanishes at the centre. -/
theorem exponentSection_vanish_of_order (e m : ℕ) (x : Vec k n) (F : Poly k n)
    (order : pointOrderAtLeast F x m) (high : n*((Fintype.card k)^e-1)<m)
    (a : Fin n →₀ ℕ) (digits : ∀ i, a i < (Fintype.card k)^e) :
    eval x (exponentSection ((Fintype.card k)^e) (pow_pos Fintype.card_pos _) a F)=0 := by
  let Q := (Fintype.card k)^e
  have hQ : 0<Q := pow_pos Fintype.card_pos _
  let L := (aeval (R:=k) x).toLinearMap.comp (exponentSection Q hQ a)
  let t (v : Vec k n) := aeval (R:=k) (fun i ↦ X i+C (v i))
  have inv : (t (-x)).comp (t x) = AlgHom.id k (Poly k n) := by ext i; simp [t]
  obtain ⟨p,char,h,prime,qeq⟩ := FiniteField.card' k
  let : CharP k p := char
  let : Fact p.Prime := ⟨prime⟩
  have factor (i : Fin n) : t (-x) (X i ^ Q) = (X i : Poly k n)^Q-C (x i) := by
    have same := FiniteField.pow_card_pow e (x i)
    have size : Q=p^(h.val*e) := by dsimp only [Q]; rw [qeq,pow_mul]
    simp only [map_pow,t,aeval_X,Pi.neg_apply,map_neg,←sub_eq_add_neg]
    rw [size,sub_pow_char_pow,←map_pow,←size,same]
  have kill (i : Fin n) (H : Poly k n) : L (H * ((X i)^Q-C (x i))) = 0 := by
    change eval x (exponentSection Q hQ a (_ * _)) = 0
    rw [mul_sub,mul_comm H (C _),C_mul',map_sub,map_smul,exponentSection_mul_X_pow Q hQ a digits]
    simp [smul_eq_C_mul,mul_comm]
  let T := t x F
  have large := (mem_pow_idealOfVars_iff m T).mp order
  have term (s : Fin n →₀ ℕ) (hs : s ∈ T.support) : L ((t (-x)) (monomial s (T.coeff s)))=0 := by
    obtain ⟨i,hi⟩ : ∃ i, Q ≤ s i := by
      by_contra! small
      have total : s.degree ≤ n*(Q-1) := by
        rw [Finsupp.degree_eq_sum]
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
          Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ ↦ Q-1) (fun i _ ↦ Nat.le_sub_one_of_lt (small i))
      exact high.not_ge ((large s hs).trans total)
    obtain ⟨v,hv⟩ := le_iff_exists_add'.mp (Finsupp.single_le_iff.mpr hi)
    rw [show monomial s (T.coeff s) = monomial v (T.coeff s) * X i^Q by
      rw [←monomial_add_single,←hv],map_mul,factor,kill]
  change L F=0
  have back : t (-x) T=F := DFunLike.congr_fun inv F
  rw [←back, T.as_sum,map_sum,map_sum]
  exact Finset.sum_eq_zero term

/-- A nonzero n-variable polynomial of degree D over a finite field
admits one nonzero equation of degree at most nD/m through all points
of multiplicity at least m. The equation is over the same field and
works also for nonreduced polynomials. -/
theorem finiteField_highMultiplicity_cover (F : Poly k n) (nz : F≠0) (m : ℕ) (hm : 0<m) :
    ∃ G : Poly k n, G≠0 ∧ m*G.totalDegree ≤ n*F.totalDegree ∧
      (∀ d : ℕ, F.IsHomogeneous d → G.IsHomogeneous G.totalDegree) ∧
      ∀ x : Vec k n, pointOrderAtLeast F x m → eval x G=0 := by
  let d := F.totalDegree
  let e := (Nat.log (Fintype.card k) (m*d)).succ
  have large : m*d<(Fintype.card k)^e := Nat.lt_pow_succ_log_self Fintype.one_lt_card _
  let Q := (Fintype.card k)^e
  have hQ : 0<Q := pow_pos Fintype.card_pos _
  let r := (n*Q)/m+1
  have full : n*Q < m*r := by
    dsimp only [r]
    have rem := Nat.mod_lt (n*Q) hm
    have eq := Nat.div_add_mod (n*Q) m
    nlinarith only [rem,eq]
  have maxr : m*r ≤ n*Q + m := by
    dsimp only [r]
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right ((Nat.mul_comm m _).trans_le (Nat.div_mul_le_self ..)) _
  obtain ⟨a,digits,nonzero⟩ := exists_exponentSection_ne_zero Q hQ (F^r) (pow_ne_zero _ nz)
  let G := exponentSection Q hQ a (F^r)
  have deg : Q*G.totalDegree ≤ d*r := (exponentSection_degree Q hQ a (F^r)).trans (by
    simpa only [d,mul_comm] using totalDegree_pow F r)
  have bound : m*G.totalDegree ≤ n*d := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    calc
      Q*(m*G.totalDegree) = m*(Q*G.totalDegree) := by ring
      _ ≤ m*(d*r) := Nat.mul_le_mul_left _ deg
      _ = (m*r)*d := by ring
      _ ≤ (n*Q+m)*d := Nat.mul_le_mul_right _ maxr
      _ < Q*(n*d+1) := by dsimp only [Q] at *; nlinarith only [large]
  refine ⟨G,nonzero,bound,fun d hom ↦ exponentSection_homogeneous Q hQ a (hom.pow r),fun x hx ↦ ?_⟩
  have raised : pointOrderAtLeast (F^r) x (m*r) := by
    unfold pointOrderAtLeast at *
    rw [map_pow,pow_mul]
    exact Ideal.pow_mem_pow hx r
  exact exponentSection_vanish_of_order e (m*r) x (F^r) raised
    ((Nat.mul_le_mul_left n (Nat.sub_le Q 1)).trans_lt full) a digits

end DimensionGrowth
