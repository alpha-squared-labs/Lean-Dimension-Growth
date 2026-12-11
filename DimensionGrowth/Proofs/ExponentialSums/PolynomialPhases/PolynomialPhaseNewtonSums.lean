/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The elementary degree bound for the additive L-polynomial on the
affine line. Newton sums are computed from the coefficients of each
monic test polynomial, over the original finite field in any
characteristic. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The Newton sums of a monic degree-n polynomial whose jth
coefficient from the top is c(j). -/
def phaseNewtonPower (n : ℕ) (c : ℕ → k) (j : ℕ) : k :=
  match j with
  | 0 => n
  | r+1 => -((r+1:ℕ):k)*c (r+1) -
      ∑ i : Fin r, c (r-i.val)*phaseNewtonPower n c (i.val+1)
termination_by j
decreasing_by have h := i.isLt; omega

private theorem newtonPower_congr (n : ℕ) (a b : ℕ → k) (j : ℕ)
    (same : ∀ i, 0 < i → i≤j → a i=b i) :
    phaseNewtonPower n a j=phaseNewtonPower n b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp only [phaseNewtonPower]
    | succ r =>
      rw [phaseNewtonPower,phaseNewtonPower,same (r+1) (by omega) le_rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      rw [same (r-i.val) (by omega) (by omega),ih (i.val+1) (by omega) (fun t ht hj ↦ same t ht (by omega))]

private theorem newtonPower_change (n : ℕ) (a b : ℕ → k) {j : ℕ} (pos : 0<j)
    (same : ∀ i, 0 < i → i<j → a i=b i) :
    phaseNewtonPower n b j=phaseNewtonPower n a j-(j:k)*(b j-a j) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have rest : (∑ i : Fin r, b (r-i.val)*phaseNewtonPower n b (i.val+1)) =
      ∑ i : Fin r, a (r-i.val)*phaseNewtonPower n a (i.val+1) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [same (r-i.val) (by omega) (by omega),
      newtonPower_congr n a b (i.val+1) (fun t ht hj ↦ same t ht (by omega))]
  rw [phaseNewtonPower,phaseNewtonPower,rest]
  ring

/-- Coefficients beyond either end are zero. -/
def monicReverseCoeff {n : ℕ} (P : MonicDegreeEq k n) (i : ℕ) : k :=
  if i≤n then P.val.coeff (n-i) else 0

/-- Sum of the values of the phase polynomial on the multiset of roots,
in Newton coordinates; the constant term is counted n times. -/
def polynomialMonicPhase (f : Polynomial k) {n : ℕ} (P : MonicDegreeEq k n) : k :=
  ∑ j ∈ Finset.range (f.natDegree+1), f.coeff j*phaseNewtonPower n (monicReverseCoeff P) j

private def monicShift {n : ℕ} (i : Fin n) (u : k) (P : MonicDegreeEq k n) : MonicDegreeEq k n :=
  ⟨P.val+monomial i.val u, by
    constructor
    · simp [coeff_monomial,i.isLt.ne,P.property.1]
    · intro j hj
      simp [coeff_monomial,(i.isLt.trans hj).ne,P.property.2 j hj]⟩

private def monicShiftEquiv {n : ℕ} (i : Fin n) (u : k) : MonicDegreeEq k n ≃ MonicDegreeEq k n where
  toFun := monicShift i u
  invFun := monicShift i (-u)
  left_inv P := Subtype.ext (by simp [monicShift])
  right_inv P := Subtype.ext (by simp [monicShift])

/-- Translation of the coefficient of X^(n−d) preserves all lower
Newton sums and changes the phase by exactly −d·lc(f)·u. -/
theorem monicPhase_coefficientTranslation (f : Polynomial k) {n : ℕ} (pos : 0<f.natDegree)
    (fits : f.natDegree≤n) (u : k) :
    ∃ e : MonicDegreeEq k n ≃ MonicDegreeEq k n, ∀ P,
      polynomialMonicPhase f (e P)=polynomialMonicPhase f P-(f.natDegree:k)*f.leadingCoeff*u := by
  let d := f.natDegree
  let j : Fin n := ⟨n-d,by dsimp only [d]; omega⟩
  refine ⟨monicShiftEquiv j u,fun P ↦ ?_⟩
  let Q := monicShift j u P
  have same (i : ℕ) (_pos : 0 < i) (small : i<d) : monicReverseCoeff P i=monicReverseCoeff Q i := by
    have le : i≤n := small.le.trans fits
    have ne : n-d≠n-i := by omega
    simp [monicReverseCoeff,Q,monicShift,j,le,coeff_monomial,ne]
  have last : monicReverseCoeff Q d=monicReverseCoeff P d+u := by
    have le : d≤n := fits
    simp [monicReverseCoeff,Q,monicShift,j,coeff_monomial,le]
  have low :
      (∑ i ∈ Finset.range d, f.coeff i*phaseNewtonPower n (monicReverseCoeff Q) i) =
      ∑ i ∈ Finset.range d, f.coeff i*phaseNewtonPower n (monicReverseCoeff P) i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [newtonPower_congr n (monicReverseCoeff P) (monicReverseCoeff Q) i
      (fun a ha small ↦ same a ha (small.trans_lt (Finset.mem_range.mp hi)))]
  have high := newtonPower_change n (monicReverseCoeff P) (monicReverseCoeff Q) pos same
  change polynomialMonicPhase f Q=_
  unfold polynomialMonicPhase
  rw [Finset.sum_range_succ,Finset.sum_range_succ,low,high]
  change _= _-(d:k)*f.leadingCoeff*u
  rw [show monicReverseCoeff Q f.natDegree=monicReverseCoeff P f.natDegree+u from last,coeff_natDegree]
  ring

/-- Enumerate the actual monic degree-n polynomials over a finite field. -/
@[instance_reducible] def monicPhaseFintype [Fintype k] (n : ℕ) : Fintype (MonicDegreeEq k n) :=
  Fintype.ofInjective (fun P i ↦ P.val.coeff i : MonicDegreeEq k n → Fin n → k) (by
    intro P Q h
    apply Subtype.ext
    ext i
    by_cases less : i<n
    · exact congrFun h ⟨i,less⟩
    · rw [P.coeff_of_ge i (le_of_not_gt less),Q.coeff_of_ge i (le_of_not_gt less)])

attribute [local instance] monicPhaseFintype

/-- The nth coefficient of the additive L-series is a sum over all
monic polynomials of degree n, including those with repeated factors. -/
def polynomialPhaseLCoeff [Fintype k] (ψ : AddChar k ℂ) (f : Polynomial k) (n : ℕ) : ℂ :=
  ∑ P : MonicDegreeEq k n, ψ (polynomialMonicPhase f P)

/-- The L-series truncates strictly below d for every degree-d phase
of degree prime to the characteristic and every nontrivial character. -/
theorem polynomialPhaseLCoeff_vanish [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (f : Polynomial k) (primeToChar : (f.natDegree:k)≠0) {n : ℕ} (fits : f.natDegree≤n) :
    polynomialPhaseLCoeff ψ f n=0 := by
  have pos : 0<f.natDegree := Nat.pos_of_ne_zero (fun eq ↦ primeToChar (by rw [eq,Nat.cast_zero]))
  have nf : f≠0 := fun eq ↦ pos.ne' (eq ▸ natDegree_zero)
  have a : -(f.natDegree:k)*f.leadingCoeff≠0 := mul_ne_zero (neg_ne_zero.mpr primeToChar)
    (leadingCoeff_ne_zero.mpr nf)
  obtain ⟨y,hy⟩ : ∃ y : k, ψ y≠1 := by
    by_contra! trivial
    exact nt (DFunLike.ext _ _ (fun y ↦ trivial y))
  let u := y/(-(f.natDegree:k)*f.leadingCoeff)
  obtain ⟨e,shift⟩ := monicPhase_coefficientTranslation f pos fits u
  have changePhase (P : MonicDegreeEq k n) : polynomialMonicPhase f (e P)=y+polynomialMonicPhase f P := by
    rw [shift]
    have h : -(f.natDegree:k)*f.leadingCoeff*u=y := mul_div_cancel₀ _ a
    linear_combination h
  let S := polynomialPhaseLCoeff ψ f n
  have cancel : (ψ y)*S=S := calc
    _ = ∑ P : MonicDegreeEq k n, ψ (polynomialMonicPhase f (e P)) := by
      simp only [S,polynomialPhaseLCoeff,changePhase,ψ.map_add_eq_mul,Finset.mul_sum]
    _ = S := e.sum_comp (fun P ↦ ψ (polynomialMonicPhase f P))
  by_contra nz
  exact hy (mul_right_cancel₀ nz (cancel.trans (one_mul S).symm))

end DimensionGrowth
