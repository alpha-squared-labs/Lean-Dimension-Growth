/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.StepanovSquareCovers
import Mathlib.Tactic

/-! Translates of the Artin–Schreier equation for x + z/x are double
covers in the other coordinate. Their upper point estimates are uniform
in the finite field for each fixed odd characteristic. -/

public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type*} [Field k]

private theorem translatedSquare_notSquare (T : k[X]) (high : 0 < T.natDegree)
    (v : k) (nz : v ≠ 0) (two : (2:k) ≠ 0) (b : k) (g : k[X]) :
    T^2-C v ≠ C b*g^2 := by
  intro eq
  have lc := congrArg Polynomial.leadingCoeff eq
  have deg : (C v).degree < (T^2).degree := degree_lt_degree (by
    rw [natDegree_C,natDegree_pow]; omega)
  rw [leadingCoeff_sub_of_degree_lt deg,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,
    leadingCoeff_pow] at lc
  have tNZ : T ≠ 0 := by rintro rfl; simp at high
  have gNZ : g.leadingCoeff ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide),mul_zero] at lc
    exact (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr tNZ)) lc
  let w := C (T.leadingCoeff/g.leadingCoeff)*g
  have scalar : (T.leadingCoeff/g.leadingCoeff)^2=b := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ gNZ)]
    exact lc
  have prod : (T-w)*(T+w) = C v := by
    have eqw : w^2=C b*g^2 := by rw [show w=_ from rfl,mul_pow,←map_pow,scalar]
    linear_combination -eqw + eq
  have nonzero : (T-w)*(T+w) ≠ 0 := prod ▸ C_ne_zero.mpr nz
  have low := congrArg Polynomial.natDegree prod
  rw [natDegree_mul (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero),natDegree_C] at low
  have cancelled : C (2:k)*T = (T-w)+(T+w) := by rw [map_ofNat]; ring
  rw [eq_C_of_natDegree_eq_zero (show (T-w).natDegree=0 by omega),
    eq_C_of_natDegree_eq_zero (show (T+w).natDegree=0 by omega),←map_add] at cancelled
  have vanish := congrArg Polynomial.natDegree cancelled
  rw [natDegree_C_mul two,natDegree_C] at vanish
  omega

/-- For a given odd characteristic p, all the translates of
x + z/x = u(y^p−y)+t satisfy a common one-sided square-root estimate
in every finite field of that characteristic, including small fields. -/
theorem kloosterman_translate_count (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k], ringChar k=p →
      ∀ z u t : k, z≠0 → u≠0 →
      (Finset.univ.filter (fun w : k×k ↦ w.2≠0 ∧
        w.2+z/w.2 = u*(w.1^p-w.1)+t)).card ≤ Fintype.card k + D*(Fintype.card k).sqrt := by
  let m := 2*p
  let Q := (2*m+4)^2
  let D := m+2*m+1+4*(2*m+4)^2*m
  refine ⟨max D (Q^2),?_⟩
  intro k _ _ char z u t nz nu
  let q := Fintype.card k
  let S := Finset.univ.filter (fun w : k×k ↦ w.2≠0 ∧ w.2+z/w.2=u*(w.1^p-w.1)+t)
  change S.card ≤ q + max D (Q^2)*q.sqrt
  by_cases large : Q ≤ q
  · have two : (2:k) ≠ 0 := Ring.two_ne_zero (char ▸ odd)
    let T := C u*((X:k[X])^p-X)+C t
    have high : 1 < p := hp.one_lt
    have dT : T.natDegree=p := by
      rw [show T=_ from rfl,natDegree_add_C,natDegree_C_mul nu,natDegree_sub_eq_left_of_natDegree_lt
        (by simpa using high),natDegree_X_pow]
    let f := T^2-C (4*z)
    have df : f.natDegree=m := by simp only [f,natDegree_sub_C,natDegree_pow,dT,m]
    have four : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by norm_num]; exact mul_ne_zero two two
    have parity := FiniteField.odd_card_of_char_ne_two (char ▸ odd)
    have even : 2 ∣ Nat.card k-1 := by rw [Nat.card_eq_fintype_card]; omega
    let R := Finset.univ.filter (fun w : k×k ↦ w.2^2=f.eval w.1)
    have count : R.card ≤ q+D*q.sqrt := by
      simpa only [Nat.card_eq_fintype_card] using stepanovSquareCover_card f m df even
        (translatedSquare_notSquare T (dT ▸ hp.pos) _ (mul_ne_zero four nz) two) (by
          rwa [Nat.card_eq_fintype_card])
    let lift (w : k×k) := (w.1,2*w.2-T.eval w.1)
    have maps (w : k×k) (hw : w ∈ S) : lift w ∈ R := by
      obtain ⟨unit,eq⟩ := (Finset.mem_filter.mp hw).2
      have centre : u*(w.1^p-w.1)+t = T.eval w.1 := by simp [T]
      rw [centre] at eq
      have root := (eq_div_iff unit).mp (show T.eval w.1-w.2=z/w.2 by linear_combination -eq)
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change (2*w.2-T.eval w.1)^2=f.eval w.1
      simp only [f,eval_sub,eval_pow,eval_C]
      linear_combination -4*root
    have injective : Function.Injective lift := by
      intro a b eq
      have x : a.1=b.1 := show (lift a).1=(lift b).1 from congrArg Prod.fst eq
      have y : 2*a.2-T.eval a.1=2*b.2-T.eval b.1 := congrArg Prod.snd eq
      rw [x] at y
      exact Prod.ext x (mul_left_cancel₀ two (sub_left_inj.mp y))
    exact (Finset.card_le_card_of_injOn lift maps injective.injOn).trans
      (count.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left ..)) _))
  · have raw := Finset.card_le_univ S
    rw [Fintype.card_prod] at raw
    have limit : q*q ≤ Q^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have root : 0 < q.sqrt := Nat.sqrt_pos.mpr (Fintype.card_pos (α:=k))
    exact raw.trans (limit.trans ((le_max_right D (Q^2)).trans ((Nat.le_mul_of_pos_right _ root).trans
      (Nat.le_add_left _ _))))

end DimensionGrowth
