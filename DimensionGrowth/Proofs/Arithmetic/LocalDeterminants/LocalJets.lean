/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
import Mathlib.Algebra.MvPolynomial.Monad
import TauCeti.Data.Finsupp.Weight

/-! Finite Taylor expansions in the original residue class of the strong coefficient-height
cutoff. The implicit coordinate is approximated by polynomials, using an inverse of the chosen
partial derivative only in the residue field. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {R : Type*} [CommRing R]

theorem eval_sub_mem {n : ℕ} {I : Ideal R} {x y : Vec R n}
    (h : ∀ j, x j - y j ∈ I) (g : Poly R n) : eval x g - eval y g ∈ I := by
  apply Ideal.Quotient.eq.mp
  rw [map_eval, map_eval]
  exact congrArg (fun z ↦ eval z (map (Ideal.Quotient.mk I) g))
    (funext fun i ↦ Ideal.Quotient.eq.mpr (h i))

/-- The linear part of the increment of a polynomial at an integral lift. -/
@[expose] def jetLinear {n : ℕ} (g : Poly R n) (a v : Vec R n) : R :=
  ∑ j, eval a (pderiv j g) * v j

private theorem jetLinear_mul_X {n : ℕ} (g : Poly R n) (s : Fin n) (a v : Vec R n) :
    jetLinear (g * X s) a v = jetLinear g a v * a s + eval a g * v s := by
  classical
  simp only [jetLinear, pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_eq_single s]
    · simp
    · intro i _ hi
      simp [pderiv_X_of_ne (Ne.symm hi)]
    · simp

/-- For two lifts in the residue class of `a` whose difference is in `J`,
linearization at `a` has error in `I * J`. Both ideal orders are retained. -/
theorem jetLinear_remainder {n : ℕ} (g : Poly R n) (I J : Ideal R) (a x y : Vec R n)
    (hx : ∀ j, x j - a j ∈ I) (hy : ∀ j, y j - a j ∈ I)
    (hxy : ∀ j, x j - y j ∈ J) :
    eval x g - eval y g - jetLinear g a (x-y) ∈ I*J := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [jetLinear]
  | add p q hp hq =>
    convert (I*J).add_mem hp hq using 1
    simp [jetLinear, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p s ih =>
    rw [jetLinear_mul_X, map_mul, map_mul, eval_X, eval_X, Pi.sub_apply]
    convert (I*J).add_mem ((I*J).add_mem ((I*J).mul_mem_left (a s) ih)
      (Ideal.mul_mem_mul (hx s) (eval_sub_mem hxy p)))
      (Ideal.mul_mem_mul (eval_sub_mem hy p) (hxy s)) using 1
    ring

/-- The affine tangent form at any chosen original row lies in the square of
the prescribed prime at every row in the class. -/
theorem tangentJet_mem_sq {k : Type*} [Field k] {n m : ℕ} {red : R →+* k}
    {g : Poly R n} {x : Fin m → Vec R n} (h : jetContext red g x) (o i : Fin m) :
    jetLinear g (x o) (x i - x o) ∈ (RingHom.ker red)^2 := by
  obtain ⟨hz, a, ha, _⟩ := h
  have hd (j) : x i j - x o j ∈ RingHom.ker red := by simp [RingHom.mem_ker, ha]
  have he := jetLinear_remainder g _ _ (x o) (x i) (x o) hd (by simp) hd
  simpa [hz, pow_two] using (RingHom.ker red * RingHom.ker red).neg_mem he

/-- Differences from the lift in the coordinates other than the implicit one. -/
@[expose] def freeIncrements {n : ℕ} (s : Fin (n+1)) (a x : Vec R (n+1)) : Vec R n :=
  fun j ↦ x (s.succAbove j) - a (s.succAbove j)

private def implicitCoordinates {n : ℕ} (s : Fin (n+1)) (a : Vec R (n+1)) (u : Poly R n) :
    Fin (n+1) → Poly R n :=
  s.insertNth u (fun j ↦ C (a (s.succAbove j)) + X j)

private theorem eval_implicitCoordinates {n : ℕ} (s : Fin (n+1)) (a x : Vec R (n+1))
    (u : Poly R n) (g : Poly R (n+1)) :
    eval (freeIncrements s a x) (aeval (implicitCoordinates s a u) g) =
      eval (s.insertNth (eval (freeIncrements s a x) u) (s.removeNth x)) g := by
  let z := freeIncrements s a x
  have E : (aeval (R := R) z).comp (aeval (implicitCoordinates s a u)) =
      aeval (s.insertNth (eval z u) (s.removeNth x)) := by
    ext j
    simp only [AlgHom.comp_apply, aeval_X]
    induction j using s.succAboveCases
    · simp [implicitCoordinates, aeval_eq_eval]
    · simp [implicitCoordinates, z, freeIncrements, Fin.removeNth]
  exact DFunLike.congr_fun E g

/-- A single polynomial in the free increments recovers the omitted coordinate
of every solution in the same class to any given positive precision. -/
theorem implicitCoordinateJet {n : ℕ} (g : Poly R (n+1)) (I : Ideal R) (a : Vec R (n+1))
    (s : Fin (n+1)) (c : R) (hc : 1 - c * eval a (pderiv s g) ∈ I) (j : ℕ) :
    ∃ u : Poly R n, ∀ x : Vec R (n+1), eval x g = 0 → (∀ b, x b - a b ∈ I) →
      x s - eval (freeIncrements s a x) u ∈ I^(j+1) := by
  classical
  induction j with
  | zero => exact ⟨C (a s), fun x _ h ↦ by simpa using h s⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u - C c * aeval (implicitCoordinates s a u) g, ?_⟩
    intro x hzero hx
    let z := freeIncrements s a x
    let v := eval z u
    let y : Vec R (n+1) := s.insertNth v (s.removeNth x)
    have hd : x s - v ∈ I^(j+1) := hu x hzero hx
    have hxy (b) : x b - y b ∈ I^(j+1) := by
      induction b using s.succAboveCases
      · simpa [y] using hd
      · simp [y]
    have small (b) : x b - y b ∈ I := by
      simpa using (Ideal.pow_le_pow_right (I := I) (show 1 ≤ j+1 by omega)) (hxy b)
    have hy (b) : y b - a b ∈ I := by
      convert I.sub_mem (hx b) (small b) using 1
      ring
    have hlin : jetLinear g a (x-y) = eval a (pderiv s g) * (x s-v) := by
      rw [jetLinear, Finset.sum_eq_single s]
      · simp [y]
      · intro b _ hbs
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hbs
        simp [y]
      · simp
    have he := jetLinear_remainder g I (I^(j+1)) a x y hx hy hxy
    rw [hzero, hlin] at he
    rw [map_sub, map_mul, eval_C, eval_implicitCoordinates]
    change x s - (v - c * eval y g) ∈ _
    rw [pow_succ']
    convert (I*I^(j+1)).sub_mem (Ideal.mul_mem_mul hc hd) ((I*I^(j+1)).mul_mem_left c he)
      using 1
    ring

/-- Exponents of monomials visible at precision `q` in coordinates in the ideal. -/
def jetExponents (n : ℕ) : ℕ → Finset (Fin n →₀ ℕ)
  | 0 => ∅
  | j+1 => (Finsupp.finite_of_degree_le j).toFinset

theorem mem_jetExponents {n q : ℕ} {d : Fin n →₀ ℕ} :
    d ∈ jetExponents n q ↔ d.degree < q := by
  cases q with
  | zero => simp [jetExponents]
  | succ q => simp [jetExponents]

theorem surfaceJet_count (q : ℕ) : (jetExponents 2 q).card = (q+1).choose 2 := by
  cases q with
  | zero => rfl
  | succ q =>
    rw [jetExponents, ← Set.ncard_eq_toFinset_card _ (Finsupp.finite_of_degree_le q)]
    exact (Finsupp.card_degree_le_eq_choose (Fin 2) q).trans (by simp)

theorem curveJet_count (q : ℕ) : (jetExponents 1 q).card = q := by
  cases q with
  | zero => rfl
  | succ q =>
    rw [jetExponents, ← Set.ncard_eq_toFinset_card _ (Finsupp.finite_of_degree_le q)]
    exact (Finsupp.card_degree_le_eq_choose (Fin 1) q).trans (by simp)

private theorem truncate_eval {n q : ℕ} (I : Ideal R) (f : Poly R n) (z : Vec R n)
    (hz : ∀ l, z l ∈ I) :
    eval z f - ∑ d ∈ jetExponents n q, f.coeff d * (∏ l, z l ^ d l) ∈ I^q := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    convert (I^q).add_mem hf hg using 1
    simp [add_mul, Finset.sum_add_distrib]
    ring
  | monomial d c =>
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    by_cases hd : d ∈ jetExponents n q
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb
        simp [coeff_monomial, Ne.symm hb]
      · simp [hd]
    · rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp [coeff_monomial, show d ≠ b from fun h ↦ hd (h ▸ hb)]), sub_zero]
      apply (I^q).mul_mem_left
      have hdeg := not_lt.mp (mt mem_jetExponents.mpr hd)
      apply (Ideal.pow_le_pow_right hdeg)
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ ↦ Ideal.pow_mem_pow (hz i) _

/-- At precision `2*w+q`, every evaluation column multiplied by the
`w`-th tangent power is generated by the monomials of degree below
`q` in the `n` free increments. All coefficients lift to the original ring. -/
theorem smoothJetGenerators {k : Type*} [Field k] {n m : ℕ} {red : R →+* k}
    (surj : Function.Surjective red) {g : Poly R (n+1)} {x : Fin m → Vec R (n+1)}
    (h : jetContext red g x) (o : Fin m) (w q : ℕ) :
    ∃ V : (Fin n →₀ ℕ) → Fin m → R, ∀ f : Poly R (n+1), ∃ c : (Fin n →₀ ℕ) → R,
      ∀ i, jetLinear g (x o) (x i - x o)^w * eval (x i) f -
        ∑ d ∈ jetExponents n q, c d * V d i ∈ (RingHom.ker red)^(2*w+q) := by
  classical
  let I := RingHom.ker red
  obtain ⟨hz, a, ha, s, hs⟩ := h
  have ht : red (eval (x o) (pderiv s g)) ≠ 0 := by
    rw [map_eval, ← pderiv_map, show red ∘ x o = a from funext (ha o)]
    exact hs
  obtain ⟨b, hb⟩ := surj (red (eval (x o) (pderiv s g)))⁻¹
  have hunit : 1 - b * eval (x o) (pderiv s g) ∈ I := by
    simp [I, RingHom.mem_ker, hb, ht]
  have diff (i j) : x i j - x o j ∈ I := by simp [I, RingHom.mem_ker, ha]
  obtain ⟨u, hu⟩ := implicitCoordinateJet g I (x o) s b hunit q
  let z (i) := freeIncrements s (x o) (x i)
  let y (i) : Vec R (n+1) := s.insertNth (eval (z i) u) (s.removeNth (x i))
  let L (i) := jetLinear g (x o) (x i-x o)
  let M (d : Fin n →₀ ℕ) (i) := ∏ l, z i l ^ d l
  refine ⟨fun d i ↦ L i ^ w * M d i, ?_⟩
  intro f
  let F := aeval (implicitCoordinates s (x o) u) f
  refine ⟨F.coeff, fun i ↦ ?_⟩
  have hxy (j) : x i j - y i j ∈ I^q := by
    induction j using s.succAboveCases
    · simpa [y, z] using (Ideal.pow_le_pow_right (I := I) (Nat.le_succ q))
        (hu (x i) (hz i) (diff i))
    · simp [y]
  have htaylor := truncate_eval (q := q) I F (z i) (fun l ↦ diff i (s.succAbove l))
  rw [show eval (z i) F = eval (y i) f from eval_implicitCoordinates s (x o) (x i) u f] at htaylor
  have he := (I^q).add_mem (eval_sub_mem hxy f) htaylor
  have hl : L i ^ w ∈ I^(2*w) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow (tangentJet_mem_sq ⟨hz, a, ha, s, hs⟩ o i) w
  rw [pow_add]
  convert Ideal.mul_mem_mul hl he using 1
  simp only [L, M, mul_add, mul_sub, Finset.mul_sum]
  ring_nf

end DimensionGrowth
