/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeOrders
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFiltration

/-! The finite-place lower order of the original maximal minors with the
Hilbert rank and the normalization used in the prime sum. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem surfaceRank_bounds {t : ℕ} (ht : 3 ≤ t) :
    let m := (t+3).choose 3 - (t-3+3).choose 3
    3*(t:ℝ)^2 ≤ 2*m ∧ 2*(m:ℝ) ≤ 9*t^2 := by
  intro m
  have eq : m = cubicPieceRank t := by
    dsimp [m]; rw [Nat.sub_add_cancel ht,choose_cubicPieceRank]; omega
  have id : 2*(m:ℝ) = 3*t*(t+1)+2 := by exact_mod_cast eq ▸ cubicPieceRank_twice t
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  constructor <;> nlinarith [sq_nonneg ((t:ℝ)-1)]

private theorem curveRank_bounds {e t : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (ht : e ≤ t) :
    let m := (t+2).choose 2 - (t-e+2).choose 2
    (e:ℝ)*t-2 ≤ m ∧ (m:ℝ) ≤ 5*t := by
  intro m
  have twice (b : ℕ) : 2*((b+2).choose 2 : ℝ) = ((b:ℝ)+2)*(b+1) := by
    have h : 2*((b+2).choose 2) = (b+2)*(b+1) := by
      rw [Nat.choose_two_right,show b+2-1 = b+1 by omega]
      exact Nat.mul_div_cancel' (by simpa only [Nat.mul_comm (b+2)] using (b+1).two_dvd_mul_add_one)
    exact_mod_cast h
  have eq : 2*(m:ℝ) = (e:ℝ)*(2*t+3-e) := by
    dsimp only [m]
    rw [Nat.cast_sub (Nat.choose_le_choose _ (by omega))]
    have h := twice (t-e)
    rw [Nat.cast_sub ht] at h
    linarith only [twice t,h]
  have ht' : (e:ℝ) ≤ t := by exact_mod_cast ht
  have lo' : (2:ℝ) ≤ e := by exact_mod_cast lo
  have hi' : (e:ℝ) ≤ 4 := by exact_mod_cast hi
  have pos := Nat.cast_nonneg e (α := ℝ)
  constructor
  · nlinarith [mul_nonneg pos (sub_nonneg.mpr hi')]
  · nlinarith [mul_nonneg pos (sub_nonneg.mpr lo'),
      mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

/-- Bounds for the row count and leading constant at the exact Hilbert rank. -/
theorem otherPrime_rankBounds {r e t : ℕ} (shape : (r=3 ∧ e=3) ∨ (r=2 ∧ 2 ≤ e ∧ e ≤ 4)) (ht : e ≤ t) :
    let m := (t+r).choose r - (t-e+r).choose r
    let c := if r = 3 then Real.sqrt 3 else (e:ℝ)^2/2
    1 ≤ t ∧ 1 ≤ r ∧ 0 ≤ c ∧ c ≤ 8 ∧ (m:ℝ) ≤ 5*(t:ℝ)^(r-1) := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,lo,hi⟩
  · have h := (surfaceRank_bounds ht).2
    simp only [ite_true,Nat.reduceSub]
    exact ⟨by omega,by decide,Real.sqrt_nonneg _,(Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩,
      by linarith [sq_nonneg (t:ℝ)]⟩
  · have h := (curveRank_bounds lo hi ht).2
    simp only [show (2:ℕ) ≠ 3 by decide,ite_false,Nat.reduceSub,pow_one]
    have ub := pow_le_pow_left₀ (Nat.cast_nonneg e : (0:ℝ) ≤ e) (by exact_mod_cast hi : (e:ℝ) ≤ 4) 2
    exact ⟨by omega,by decide,by positivity,by linarith,h⟩

/-- The local order works on every row of the original evaluation matrix.
The set u is prescribed and may depend on the residue prime. -/
theorem otherPrime_matrixOrder (pts : Claim.finiteFieldHypersurfaceCount) (r e : ℕ)
    (shape : (r=3 ∧ e=3) ∨ (r=2 ∧ 2 ≤ e ∧ e ≤ 4)) :
    ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (t : ℕ), e ≤ t →
    let m := (t+r).choose r - (t-e+r).choose r
    let M := (if r = 3 then Real.sqrt 3 else (e:ℝ)^2/2)*t^r
    ∀ (k : Type) [Field k] [Fintype k] (l : ℝ), 1 ≤ l → q₀*l^2 < Fintype.card k →
    ∀ {R : Type} [CommRing R] [IsDedekindDomain R] (red : R →+* k), Function.Surjective red →
    RingHom.ker red ≠ ⊥ → ∀ (g : Poly R r), (MvPolynomial.map red g).totalDegree = e →
    Irreducible (geometric (MvPolynomial.map red g)) →
    ∀ (x : Fin m → Vec R r), (∀ i, eval (x i) g = 0) → ∀ u : Finset (Fin m),
    (∀ i, i ∉ u → ∃ j, red (eval (x i) (pderiv j g)) ≠ 0) →
    let I := monomialIdeal x t
    I ≠ ⊥ → let q : ℝ := Fintype.card k
      M/q-(C/l)*(M/q)-(5*t:ℝ)*(u.card/q)-19*(t:ℝ)^(r-1) ≤
        ((sSup {i : ℕ | I ≤ (RingHom.ker red)^i} : ℕ):ℝ) := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,he,small⟩
  · obtain ⟨C,q₀,hC,hq,bound⟩ := otherPrime_surfaceMinor pts
    refine ⟨C,q₀,hC,hq,?_⟩
    intro t ht m M k _ _ l hl big R _ _ red sur nz g deg irr x on u good I nI q
    have l2 := one_le_pow₀ (n := 2) hl
    have large := (le_mul_of_one_le_right (by linarith : 0 ≤ q₀) l2).trans big.le
    have ql := (le_mul_of_one_le_left (sq_nonneg l) hq).trans big.le
    have ord := minorOrder_of_power nI (RingHom.ker_isPrime red).ne_top
      (bound k large red sur nz g deg irr t m x on u good)
    obtain ⟨ml,mh⟩ := surfaceRank_bounds ht
    have b := surfaceMinor_leadingOrder t m u.card (by omega) ml mh (hq.trans large)
      (by linarith : 0 < l) hC ql ord
    dsimp only at b
    simp only [M,ite_true,Nat.reduceSub]
    linarith only [b,sq_nonneg (t:ℝ),
      mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) (div_nonneg (Nat.cast_nonneg u.card)
        (by linarith only [hq,large] : (0:ℝ) ≤ q))]
  · obtain ⟨C,q₀,hC,hq,bound⟩ := otherPrime_curveMinor pts e he
    refine ⟨C,q₀,hC,hq,?_⟩
    intro t ht m M k _ _ l hl big R _ _ red sur nz g deg irr x on u good I nI q
    have l2 := one_le_pow₀ (n := 2) hl
    have large := (le_mul_of_one_le_right (by linarith : 0 ≤ q₀) l2).trans big.le
    have ql := (le_mul_of_one_le_left (sq_nonneg l) hq).trans big.le
    have ord := minorOrder_of_power nI (RingHom.ker_isPrime red).ne_top
      (bound k large red sur nz g deg irr t m x on u good)
    obtain ⟨ml,mh⟩ := curveRank_bounds he small ht
    simp only [M,show (2:ℕ) ≠ 3 by decide,ite_false,Nat.reduceSub,pow_one]
    apply curveMinor_leadingOrder e t m u.card small (by omega) ml mh (hq.trans large)
      (by linarith : 0 < l) hC ql
    simpa only [Real.sqrt_eq_rpow] using ord

end DimensionGrowth
