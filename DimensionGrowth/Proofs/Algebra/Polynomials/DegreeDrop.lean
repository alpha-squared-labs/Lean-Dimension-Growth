/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.FilteredEvaluation
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Algebra.BigOperators.Intervals

/-! The plane-curve branch of the strong coefficient-height cutoff. Division takes place over the residue
field in graded lexicographic order, so the leading term need not be a pure
power. Lifting the division identity costs at most `e-b` degrees per step. -/

public noncomputable section
open MvPolynomial MonomialOrder
open scoped MonomialOrder BigOperators
namespace DimensionGrowth

private def standardMonomials (a : Fin 2 →₀ ℕ) (D : ℕ) :=
  (jetExponents 2 (D+1)).filter (fun d ↦ ¬ a ≤ d)

private theorem standardMonomials_card (a : Fin 2 →₀ ℕ) {D : ℕ} (hD : a.degree ≤ D) :
    (standardMonomials a D).card ≤ a.degree*(D+1) := by
  classical
  let S := jetExponents 2 (D+1)
  let T := jetExponents 2 (D-a.degree+1)
  have he : S.filter (a ≤ ·) = T.image (a+·) := by
    ext d
    simp only [S, T, Finset.mem_filter, Finset.mem_image, mem_jetExponents, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hd, ha⟩
      have hadd : a + (d-a) = d := add_tsub_cancel_of_le ha
      have h := congrArg Finsupp.degree hadd
      rw [map_add] at h
      exact ⟨d-a, by omega, hadd⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by rw [map_add]; omega, le_add_of_nonneg_right (by exact bot_le : 0 ≤ z)⟩
  have hc := Finset.card_filter_add_card_filter_not (s := S) (p := (a ≤ ·))
  rw [he, Finset.card_image_of_injective _ (add_right_injective a)] at hc
  change T.card + (standardMonomials a D).card = S.card at hc
  simp only [S, T, surfaceJet_count] at hc
  suffices aux : ∀ r ≤ D, (D+1+1).choose 2 ≤ (D-r+1+1).choose 2 + r*(D+1) by
    have := aux a.degree hD; omega
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := ih (by omega)
    have hpas : (D-r+1+1).choose 2 = (D-r+1) + (D-r+1).choose 2 := by
      simpa using Nat.choose_succ_succ (D-r+1) 1
    rw [show D-(r+1)+1+1 = D-r+1 by omega, Nat.succ_mul]
    omega

private theorem degree_map_eq_of_support {R k : Type*} [CommRing R] [Field k] {n : ℕ}
    {F : Poly R n} {f : Poly k n} (h : F.support = f.support) : F.totalDegree = f.totalDegree := by
  simp only [totalDegree, h]

/-- Simultaneous column generators on the original curve for all degree-t
polynomials at precision `j+1`. -/
theorem curveDrop_columns {R k : Type*} [CommRing R] [Field k] (red : R →+* k)
    (surj : Function.Surjective red) {m : ℕ} (g : Poly R 2) (x : Fin m → Vec R 2)
    (hz : ∀ i, eval (x i) g = 0) {e b t : ℕ} (hg : g.totalDegree = e)
    (hb : (MvPolynomial.map red g).totalDegree = b) (hbpos : 0 < b) (hbe : b ≤ e) (het : e ≤ t)
    (j : ℕ) :
    ∃ c ≤ b*(t+j*(e-b)+1), ∀ (d : Fin m → Fin 2 → ℕ), (∀ l, ∑ s, d l s ≤ t) →
      columnApproximation (RingHom.ker red) (Matrix.of (fun i l ↦ ∏ s, x i s ^ d l s)) (j+1) c := by
  classical
  let G := MvPolynomial.map red g
  have hG : G ≠ 0 := fun h ↦ by simp_all [G, ← hb]
  let a := degLex.degree G
  have ha : a.degree = b := degree_degLexDegree.trans hb
  let D := t+j*(e-b)
  let T := standardMonomials a D
  let V (d : T) (i : Fin m) := eval (x i) (monomial d.val 1)
  let W := Submodule.span R (Set.range V)
  refine ⟨Fintype.card T, ?_, fun d hd ↦ columnApproximation_of_evalSpan x _ _ _ V ?_ d hd⟩
  · simpa [ha, D, T] using standardMonomials_card a (D := D) (by dsimp [D]; omega)
  intro f hf
  apply liftEvaluationSpan (RingHom.ker red) x W t (e-b) (j+1) _ f hf
  intro r hr p hp
  let t' := t+r*(e-b)
  have hD : t' ≤ D := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hr)) _
  let P := MvPolynomial.map red p
  have hP : P.totalDegree ≤ t' := (Finset.sup_mono (support_map_subset red p)).trans hp
  obtain ⟨H, rem, hdiv, hlead, hrem⟩ := degLex.div_single (isUnit_iff_ne_zero.mpr
    (degLex.leadingCoeff_ne_zero_iff.mpr hG)) P
  have hprod : (G*H).totalDegree ≤ t' := (degLex_totalDegree_monotone hlead).trans hP
  have hH : H.totalDegree ≤ t'-b := by
    by_cases h : H = 0
    · simp [h]
    · rw [totalDegree_mul_of_isDomain hG h, hb] at hprod
      omega
  have hrdeg : rem.totalDegree ≤ t' := by
    rw [show rem = P-G*H by rw [hdiv]; ring]
    exact (totalDegree_sub _ _).trans (max_le hP hprod)
  obtain ⟨H', hHmap, hHs⟩ := liftPolynomial_support red surj H
  obtain ⟨rem', hRmap, hRs⟩ := liftPolynomial_support red surj rem
  let E := p-rem'-g*H'
  have hHt := (degree_map_eq_of_support hHs).le.trans hH
  have hRt := (degree_map_eq_of_support hRs).le.trans hrdeg
  have hEt : E.totalDegree ≤ t+(r+1)*(e-b) := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact ((totalDegree_sub _ _).trans (max_le hp hRt)).trans (by nlinarith)
    · apply (totalDegree_mul _ _).trans
      have hbt : b ≤ t' := hbe.trans (het.trans (Nat.le_add_right ..))
      rw [hg, Nat.add_mul, one_mul]
      change e+H'.totalDegree ≤ t+(r*(e-b)+(e-b))
      dsimp [t'] at hHt hbt
      omega
  have hzero : MvPolynomial.map red E = 0 := by
    simp only [E, map_sub, map_mul, hRmap, hHmap]
    change P-rem-G*H = 0
    rw [hdiv]; ring
  refine ⟨(fun i ↦ eval (x i) rem'), ?_, E, hEt, ?_, fun i ↦ ?_⟩
  · have hmem (d : rem'.support) : d.val ∈ T := by
      refine Finset.mem_filter.mpr ⟨mem_jetExponents.mpr ?_, hrem _ (hRs ▸ d.property)⟩
      exact Nat.lt_succ_of_le ((le_totalDegree d.property).trans (hRt.trans hD))
    let v (d : rem'.support) := V ⟨d.val, hmem d⟩
    have heq : (fun i ↦ eval (x i) rem') = ∑ d : rem'.support, rem'.coeff d.val • v d := by
      funext i
      simpa [v, V, Finset.sum_apply] using eval_support_sum rem' (x i)
    rw [heq]
    exact W.sum_mem fun d _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (⟨d.val, hmem d⟩ : T)))
  · intro d
    simpa [RingHom.mem_ker, coeff_map] using congrArg (fun q : Poly k 2 ↦ q.coeff d) hzero
  · simp [E, hz]

private theorem sumLinear (A B : ℝ) (J : ℕ) :
    (∑ r ∈ Finset.range J, (A-B*r)) = J*A - B*(J:ℝ)*(J-1)/2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- The finite deficit sum for all plane degrees `1 ≤ b < e ≤ 4`, with an
explicit absolute linear error. -/
theorem curveDrop_deficit {t e b : ℕ} (hb : 0 < b) (hbe : b ≤ e) (he : e ≤ 4) (het : e ≤ t)
    (c : ℕ → ℕ) (hc : ∀ r, c (r+1) ≤ b*(t+r*(e-b)+1)) :
    ⌊((e:ℝ)-b)*t^2/(2*b)-12*t⌋₊ ≤ ∑ r ∈ Finset.range (t/b+1),
      (e*(t+1)-e*(e-1)/2-c (r+1)) := by
  let J := t/b+1
  let A : ℝ := e-b
  have hA : 0 ≤ A := sub_nonneg.mpr (by exact_mod_cast hbe)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h₀ : b*(J-1) ≤ t := by simpa [J] using Nat.mul_div_le t b
  have h₁ : t ≤ b*J := by
    dsimp [J]
    have hh := Nat.mod_lt t hb
    have heq := Nat.mod_add_div t b
    rw [Nat.mul_add, mul_one]
    omega
  have hJ : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have hJt : J ≤ 2*t := by
    dsimp [J]; have := Nat.div_le_self t b; omega
  have hu : (t:ℝ) ≤ b*(J:ℝ) := by exact_mod_cast h₁
  have hl : (b:ℝ)*((J:ℝ)-1) ≤ t := by
    simpa only [Nat.cast_mul, Nat.cast_sub hJ, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h₀
  have hrect : (t:ℝ)^2/(2*b) ≤ J*t-(b:ℝ)*J*(J-1)/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hj' : (1:ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith [mul_nonneg (show 0 ≤ (b:ℝ)-(b*J-t) by linarith)
      (show 0 ≤ (b:ℝ)+(b*J-t) by linarith), mul_nonneg (sq_nonneg (b:ℝ)) (sub_nonneg.mpr hj')]
  have hconst : e*(e-1)/2 ≤ 6 := by interval_cases e <;> decide
  let m := e*(t+1)-e*(e-1)/2
  have hm : (e:ℝ)*(t+1) ≤ (m:ℝ)+6 := by
    exact_mod_cast (show e*(t+1) ≤ m+6 by dsimp [m]; omega)
  have hrow (r : ℕ) :
      (A*t-6) - (A*b)*r ≤ ((m-c (r+1) : ℕ) : ℝ) := by
    have hct : (c (r+1) : ℝ) ≤ (b:ℝ)*(t+r*((e:ℝ)-b)+1) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hbe] using
        (Nat.cast_le (α := ℝ)).mpr (hc r)
    have hsub : (m:ℝ) ≤ ((m-c (r+1) : ℕ) : ℝ)+c (r+1) := by
      exact_mod_cast (show m ≤ (m-c (r+1))+c (r+1) by omega)
    dsimp [A]
    nlinarith
  apply Nat.floor_le_of_le
  rw [Nat.cast_sum]
  calc
    _ ≤ (J:ℝ)*(A*t-6) - (A*b)*J*(J-1)/2 := by
      have hJ' : (J:ℝ) ≤ 2*t := by exact_mod_cast hJt
      change A*(t:ℝ)^2/(2*b)-12*t ≤ _
      rw [mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hrect hA]
    _ = _ := (sumLinear (A*t-6) (A*b) J).symm
    _ ≤ _ := Finset.sum_le_sum fun r _ ↦ hrow r

/-- The plane-curve assertion of `Claim.localSmithGain` holds for every specified residue
map of a number ring, with the same constant 12 throughout the degree range. -/
theorem curveDrop_minorIdeal {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (surj : Function.Surjective red) (hchar : 5 < ringChar k)
    {e b t : ℕ} (hb : 1 ≤ b) (hbe : b < e) (he : e ≤ 4) (het : e ≤ t)
    (g : Poly (Integers K) 2) (x : Fin (e*(t+1)-e*(e-1)/2) → Vec (Integers K) 2)
    (hg : g.totalDegree = e) (hG : (MvPolynomial.map red g).totalDegree = b)
    (hz : ∀ i, eval (x i) g = 0) :
    monomialIdeal x t ≤ (RingHom.ker red)^⌊((e:ℝ)-b)*t^2/(2*b)-12*t⌋₊ := by
  let P := RingHom.ker red
  let : P.IsPrime := RingHom.ker_isPrime red
  have hp : P ≠ ⊥ := residueKernel_ne_bot red (by omega)
  choose c hc happ using curveDrop_columns red surj g x hz hg hG hb hbe.le het
  let bnd := fun j ↦ c (j-1)
  refine (monomialIdeal_of_precision P hp x t (t/b+1) bnd (fun d hd j _ ↦ by
    simpa [bnd] using happ j d hd)).trans (Ideal.pow_le_pow_right ?_)
  apply curveDrop_deficit hb hbe.le he het bnd
  simpa [bnd] using hc

end DimensionGrowth
