/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.Stepanov.AuxiliaryPolynomial
import TauCeti.FieldTheory.Finite.Stepanov.Interpolation
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.GroupWithZero.Units.CardPowEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! A one-sided Stepanov bound for plane double covers in odd characteristic.
The interpolation and nonvanishing inputs come from TauCeti. We choose the
degrees and the multiplicity together to retain the leading coefficient one. -/

public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- A Stepanov polynomial gives the multiplicity budget for the
nonzero square values of a polynomial of degree `m`. -/
theorem stepanovSquareValues (f : k[X]) (m u : ℕ) (deg : f.natDegree = m)
    (odd : 2 ∣ Nat.card k - 1) (nsq : ∀ (b : k) (g : k[X]), f ≠ C b * g^2)
    (scale : 2*u ≤ Nat.card k) (room : 2*((2*m+1)*u^2)+m < Nat.card k) :
    2*u * (Finset.univ.filter (fun x : k ↦ f.eval x ^ ((Nat.card k-1)/2) = 1)).card ≤
      Nat.card k*u + ((Nat.card k-1)/2)*m + (2*m+1)*u^2 := by
  let q := Nat.card k
  let c := (q-1)/2
  let D := (2*m+1)*u^2
  have conditions : ∑ l ∈ Finset.range (2*u), (l*f.natDegree + D + (u+1)) < 2*(u+1)*(D+1) := by
    rw [deg]
    calc
      _ ≤ ∑ _l ∈ Finset.range (2*u), (2*u*m+D+(u+1)) := Finset.sum_le_sum fun l hl ↦ by
        have h := (Finset.mem_range.mp hl).le
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right m h) _) _
      _ = 2*u*(2*u*m+D+(u+1)) := by simp
      _ < _ := by dsimp only [D]; nlinarith
  obtain ⟨A,nonnull,cols,rows,jets⟩ :=
    exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero (c:=c) scale f conditions
  have np (b : k) (g : k[X]) (l : ℕ) (hl : 1<l) (dl : l ∣ 2) : f ≠ C b * g^l := by
    have le := Nat.le_of_dvd (by decide : 0<2) dl
    have eq : l=2 := by omega
    exact eq ▸ nsq b g
  let R := ∑ i : Fin 2, f^(i.val*c) * (A i).eval (X^q)
  have nonzero : R ≠ 0 := by
    change (∑ i : Fin 2, f ^ (i.val*((Nat.card k - 1)/2)) * (A i).eval (X^(Nat.card k))) ≠ 0
    intro zero
    obtain ⟨i,hi⟩ := nonnull
    exact hi ((sum_pow_mul_eval_X_pow_eq_zero_iff odd np cols (by simpa [D,deg] using room)).mp zero i)
  let S := Finset.univ.filter (fun x : k ↦ f.eval x ^ c=1)
  have budget : 2*u*S.card ≤ R.natDegree :=
    mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero nonzero
      (fun x hx ↦ jets x (Finset.mem_filter.mp hx).2)
  have evalDegree (i : Fin 2) : ((A i).eval (X^q)).natDegree ≤ D+q*u := by
    rw [eval_eq_sum_range' (rows i)]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have le : j ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply natDegree_mul_le.trans
    simp only [← pow_mul, natDegree_X_pow]
    exact Nat.add_le_add (cols i j) (Nat.mul_le_mul_left q le)
  apply budget.trans
  apply natDegree_sum_le_of_forall_le
  intro i _
  have small : i.val*c ≤ c := (Nat.mul_le_mul_right c (show i.val≤1 from Nat.le_of_lt_succ i.isLt)).trans_eq (Nat.one_mul c)
  have bound := Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_right f.natDegree small)) (evalDegree i)
  rw [deg] at bound
  exact natDegree_mul_le.trans (bound.trans_eq (by dsimp only [D,c,q]; omega))

/-- For every degree the affine double cover `y² = f(x)` has at most
`q + C(m) √q` points, uniformly in the odd finite field and in the
coefficients whenever `f` is not a scalar times a square. -/
theorem stepanovSquareCover_card (f : k[X]) (m : ℕ) (deg : f.natDegree = m)
    (odd : 2 ∣ Nat.card k - 1) (nsq : ∀ (b : k) (g : k[X]), f ≠ C b*g^2)
    (large : (2*m+4)^2 ≤ Nat.card k) :
    (Finset.univ.filter (fun p : k × k ↦ p.2^2=f.eval p.1)).card ≤
      Nat.card k + (m + 2*m+1 + 4*(2*m+4)^2*m) * (Nat.card k).sqrt := by
  let q := Nat.card k
  let a := 2*m+4
  let u := q.sqrt/a
  have aPos : 0<a := by dsimp [a]; omega
  have aSmall : a ≤ q.sqrt := Nat.le_sqrt'.mpr large
  have uPos : 0<u := Nat.div_pos aSmall aPos
  have lower : u*a ≤ q.sqrt := Nat.div_mul_le_self _ _
  have upper : q.sqrt < (u+1)*a := (Nat.div_lt_iff_lt_mul aPos).mp (Nat.lt_succ_self u)
  have rootLe : u ≤ q.sqrt := (Nat.le_mul_of_pos_right u aPos).trans lower
  have lowSquare : (u*a)^2 ≤ q := (Nat.pow_le_pow_left lower 2).trans (Nat.sqrt_le' q)
  have highSquare : q ≤ 4*a^2*u^2 := by
    have pre : q.sqrt+1 ≤ 2*u*a := upper.trans_le (Nat.mul_le_mul_right a (by omega))
    exact (Nat.lt_succ_sqrt' q).le.trans ((Nat.pow_le_pow_left pre 2).trans_eq (by ring))
  have room : 2*((2*m+1)*u^2)+m < q := by
    have coef : 4*m+2 + (m+1) ≤ a^2 := by dsimp only [a]; nlinarith
    have one : 1 ≤ u^2 := Nat.one_le_pow _ _ uPos
    have reserve := Nat.mul_le_mul_left (m+1) one
    apply lt_of_lt_of_le _ lowSquare
    nlinarith only [reserve, Nat.mul_le_mul_right (u^2) coef]
  have scale : 2*u ≤ q := by
    have coef : 2 ≤ a := by dsimp only [a]; omega
    have le : u*a ≤ q := (Nat.le_self_pow (by decide : 2≠0) (u*a)).trans lowSquare
    exact (Nat.mul_le_mul_left u coef).trans' (Nat.mul_comm 2 u).le |>.trans le
  let S := Finset.univ.filter (fun x : k ↦ f.eval x ^ ((q-1)/2) = 1)
  let N := Finset.univ.filter (fun p : k × k ↦ p.2^2=f.eval p.1)
  have roots : (Finset.univ.filter (fun x : k ↦ f.eval x=0)).card ≤ m := by
    have nz : f ≠ 0 := fun eq ↦ nsq 0 0 (by simp [eq])
    have subset : Finset.univ.filter (fun x : k ↦ f.eval x=0) ⊆ f.roots.toFinset := fun x hx ↦
      Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (Finset.mem_filter.mp hx).2)
    exact (Finset.card_le_card subset).trans (f.roots.toFinset_card_le.trans (f.card_roots'.trans_eq deg))
  have fibres : N.card ≤ m + 2*S.card := by
    have eq := TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul (by decide : 2≠0) f.eval
    rw [Nat.gcd_eq_right odd] at eq
    exact eq.le.trans (Nat.add_le_add_right roots _)
  have jets := stepanovSquareValues f m u deg odd nsq scale room
  change 2*u*S.card ≤ q*u + ((q-1)/2)*m + (2*m+1)*u^2 at jets
  have half : (q-1)/2 ≤ 4*a^2*u^2 := (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans highSquare)
  let C := m + (2*m+1) + 4*a^2*m
  have scaled : N.card*u ≤ (q+C*u)*u := by
    have uSq : u ≤ u^2 := Nat.le_self_pow (by decide : 2≠0) _
    dsimp only [C]
    nlinarith only [Nat.mul_le_mul_right u fibres, jets, Nat.mul_le_mul_right m half,
      Nat.mul_le_mul_right m uSq]
  exact (Nat.le_of_mul_le_mul_right scaled uPos).trans (Nat.add_le_add_left (Nat.mul_le_mul_left C rootLe) q)

end DimensionGrowth
