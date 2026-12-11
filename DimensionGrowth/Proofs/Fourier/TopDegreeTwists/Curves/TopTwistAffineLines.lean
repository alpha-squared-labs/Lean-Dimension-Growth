/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
import Mathlib.Combinatorics.Nullstellensatz
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-! A complete polynomial phase on affine space admits parallel ground-field
lines of its exact degree. Univariate Weil on these lines gives the generic
`Claim.topDegreeTwists` half power for every nonconstant polynomial of small degree. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- For every original-field character, one half power is saved on the complete
affine grid, uniformly in the number of variables and in all the coefficients.
The top homogeneous part can be entirely singular. -/
theorem topTwist_fullGridPolynomial {k : Type} [Field k] [Fintype k] {n : ℕ}
    (P : Poly k n) (pos : 0<P.totalDegree) (small : P.totalDegree<ringChar k)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x P)‖ ≤
      ((P.totalDegree-1:ℕ):ℝ) * residueSize k^((n:ℝ)-1/2) := by
  let q := residueSize k
  let H := homogeneousComponent P.totalDegree P
  have nz : P≠0 := by rintro rfl; simp at pos
  have cap : H.totalDegree ≤ P.totalDegree := (homogeneousComponent_mem ..).totalDegree_le
  have size : P.totalDegree < Fintype.card k :=
    small.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨a,ha,bound⟩ := P.support.exists_max_image (fun d ↦ d.degree) (support_nonempty.mpr nz)
  have deg : P.totalDegree=a.degree := le_antisymm (Finset.sup_le fun b hb ↦ bound b hb) (le_totalDegree ha)
  have coeff : H.coeff a ≠ 0 := by simpa only [H,coeff_homogeneousComponent,deg,ite_true] using mem_support_iff.mp ha
  have hdeg : H.totalDegree=a.degree := (cap.trans deg.le).antisymm (le_totalDegree (mem_support_iff.mpr coeff))
  obtain ⟨v,_,nv⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero H a coeff hdeg
    (fun _ ↦ (Finset.univ:Finset k)) (fun i ↦ by rw [Finset.card_univ]; have := Finsupp.le_degree i a; omega)
  have primeToChar : (P.totalDegree:k) ≠ 0 := by
    intro h
    exact (not_le_of_gt small) (Nat.le_of_dvd pos ((ringChar.spec k _).mp h))
  let term (x : Vec k n) := ψ (eval x P)
  let c : ℝ := (P.totalDegree-1:ℕ)
  have estimate (x : Vec k n) : ‖∑ t : k,term (x+t • v)‖ ≤ c*Real.sqrt q := by
    let L := aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X) P
    have top : L.coeff P.totalDegree = eval v H :=
      P.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id k) x v le_rfl
    have degree : L.natDegree=P.totalDegree := le_antisymm
      (P.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id k) x v)
      (Polynomial.le_natDegree_of_ne_zero (top ▸ nv))
    simpa only [L,eval_aeval_C_add_C_mul_X,degree,term,c,q] using
      polynomialPhase_weilBound ψ nt L (degree ▸ primeToChar)
  have total : (Fintype.card k:ℂ)*(∑ x,term x)=∑ x : Vec k n,∑ t : k,term (x+t • v) := by
    rw [Finset.sum_comm]
    have move (t : k) : (∑ x : Vec k n,term (x+t • v))=∑ x,term x :=
      Equiv.sum_comp (Equiv.addRight _) _
    simp_rw [move]; simp
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have sums : q*‖∑ x,term x‖ ≤ q^n*(c*Real.sqrt q) := by
    rw [show q=‖(Fintype.card k:ℂ)‖ by simp [q,residueSize],←norm_mul,total]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _x : Vec k n,c*Real.sqrt q := Finset.sum_le_sum fun x _ ↦ estimate x
      _ = _ := by simp [Vec,q,residueSize]
  have powers : q^n*(c*Real.sqrt q)=q*(c*q^((n:ℝ)-1/2)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast q n,show q*(c*q^((n:ℝ)-1/2))=c*(q^((n:ℝ)-1/2)*q^((1:ℝ))) by simp; ring,
      ←Real.rpow_add qp,show (n:ℝ)-1/2+1=(n:ℝ)+1/2 by ring,Real.rpow_add qp]
    ring
  simpa only [phaseSum,Set.mem_univ,ite_true,term,c,q] using
    (le_of_mul_le_mul_left (sums.trans_eq powers) qp)

end DimensionGrowth
