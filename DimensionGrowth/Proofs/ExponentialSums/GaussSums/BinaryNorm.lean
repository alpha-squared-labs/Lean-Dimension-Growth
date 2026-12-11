/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.IntegralDivisors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! The nonzero binary norm fibres in the proof of `Claim.quadrics`. -/

public noncomputable section
open NumberField Polynomial
open scoped BigOperators IntermediateField

namespace DimensionGrowth

/-- Adjoin a square root of an algebraic integer. This includes the split
case and keeps the degree bound on the actual field of the two factors. -/
theorem integralSquareRootField {K : Type} [Field K] [NumberField K] (d : 𝓞 K) :
    ∃ L : IntermediateField K (Alg K), FiniteDimensional K L ∧ Module.finrank K L ≤ 2 ∧
      ∃ s : 𝓞 L, s^2 = algebraMap (𝓞 K) (𝓞 L) d := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (Alg K) (d : K)) (by decide : 0 < 2)
  let f : K[X] := X^2 - C (d : K)
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
  have heval : aeval t f = 0 := by simp [f, ht]
  have hi : IsIntegral K t := ⟨f, hf, heval⟩
  let L := K⟮t⟯
  have rank : Module.finrank K L ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi]
    simpa only [f, natDegree_X_pow_sub_C] using natDegree_le_of_dvd (minpoly.dvd K t heval) hf.ne_zero
  let u : L := IntermediateField.AdjoinSimple.gen K t
  have hu : u^2 = algebraMap K L (d : K) := Subtype.ext ht
  have integr : IsIntegral ℤ u := IsIntegral.of_pow (by decide : 0 < 2)
    (hu ▸ (show IsIntegral ℤ (algebraMap K L (d : K)) from IsIntegral.algebraMap d.property))
  exact ⟨L, IntermediateField.adjoin.finiteDimensional hi, rank, ⟨u, integr⟩, Subtype.ext hu⟩

/-- A nonzero fibre x²−dy²=m, with d ≠ 0, has O(T^ε) integral solutions
of house at most T in each coordinate if d also has house at most T.
Uniformity includes all K with [K:ℚ] ≤ D, d and the right hand side. -/
theorem binaryNormSolutions_bound (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ d m : 𝓞 K, d ≠ 0 → m ≠ 0 → ∀ T : ℝ, 2 ≤ T → (∀ v : InfinitePlace K, v (d : K) ≤ T) →
        CardBound {p : 𝓞 K × 𝓞 K | p.1^2-d*p.2^2 = m ∧
          ∀ v : InfinitePlace K, v (p.1 : K) ≤ T ∧ v (p.2 : K) ≤ T} (C*T^ε) := by
  classical
  obtain ⟨C, hC, count⟩ := boundedElementDivisors (2*D) (4*D) (show 0 < ε/3 by positivity)
  refine ⟨C,hC,?_⟩
  intro K _ _ hK d m hd hm T hT hΔ
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 ≤ T := by linarith
  let S := {p : 𝓞 K × 𝓞 K | p.1^2-d*p.2^2 = m ∧
    ∀ v : InfinitePlace K, v (p.1 : K) ≤ T ∧ v (p.2 : K) ≤ T}
  change CardBound S _
  rcases Set.eq_empty_or_nonempty S with hempty | ⟨p₀, hp₀⟩
  · rw [hempty]
    exact ⟨Set.finite_empty, by simp; positivity⟩
  obtain ⟨L, hfin, hr, s, hs⟩ := integralSquareRootField d
  let : FiniteDimensional K L := hfin
  let : NumberField L := NumberField.of_module_finite K L
  have hL : Module.finrank ℚ L ≤ 2*D := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul hr hK
  let ι := algebraMap (𝓞 K) (𝓞 L)
  have inj : Function.Injective ι := fun x y h ↦ Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
  have nonzero : ι m ≠ 0 := fun h ↦ hm (inj (h.trans ι.map_zero.symm))
  have hs₀ : s ≠ 0 := by
    rintro rfl
    have h : ι d = ι 0 := by simpa [ι] using hs.symm
    exact hd (inj h)
  let plus (p : 𝓞 K × 𝓞 K) := ι p.1+s*ι p.2
  let minus (p : 𝓞 K × 𝓞 K) := ι p.1-s*ι p.2
  have product {p} (hp : p ∈ S) : plus p * minus p = ι m := by
    calc
      _ = (ι p.1)^2 - s^2*(ι p.2)^2 := by dsimp [plus,minus]; ring
      _ = _ := by rw [hs, ← hp.1, map_sub, map_mul, map_pow, map_pow]
  have hinj : Set.InjOn plus S := by
    intro p hp q hq h
    have hn : plus p ≠ 0 := left_ne_zero_of_mul (product hp ▸ nonzero)
    have h' : minus p = minus q := mul_left_cancel₀ hn ((product hp).trans (h ▸ product hq).symm)
    have hx : ι p.1 = ι q.1 := by
      apply mul_left_cancel₀ (show (2 : 𝓞 L) ≠ 0 by norm_num)
      dsimp only [plus, minus] at h h'
      linear_combination h + h'
    have hy : ι p.2 = ι q.2 := by
      apply mul_left_cancel₀ hs₀
      exact add_left_cancel (show ι p.1 + s*ι p.2 = ι p.1 + s*ι q.2 by simpa only [plus, hx] using h)
    exact Prod.ext (inj hx) (inj hy)
  have bounds {p} (hp : p ∈ S) (w : InfinitePlace L) :
      w (plus p : L) ≤ T^3 ∧ w (minus p : L) ≤ T^3 := by
    let v := w.comap (algebraMap K L)
    have hd' : w (ι d : L) ≤ T := hΔ v
    have hsq : w (s : L)^2 = w (ι d : L) := by rw [← map_pow]; exact congrArg w (congrArg Subtype.val hs)
    have hsp : w (s : L) ≤ T := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hT₀
      (hsq.le.trans (hd'.trans (by nlinarith [mul_nonneg hT₀ (sub_nonneg.mpr hT₁)])))
    have hb : w (ι p.1 : L) + w ((s : L)*(ι p.2 : L)) ≤ T^3 := by
      rw [map_mul]
      refine (add_le_add (hp.2 v).1 (mul_le_mul hsp (hp.2 v).2 (apply_nonneg ..) hT₀)).trans ?_
      nlinarith [mul_nonneg (by linarith : 0 ≤ T-2) (sq_nonneg T)]
    exact ⟨(w.val.add_le _ _).trans hb, (w.val.sub_le_add _ _).trans hb⟩
  have hnorm : ((Ideal.span {ι m}).absNorm : ℝ) ≤ (T^3)^(4*D) := by
    rw [absNorm_span_eq_abs_fieldNorm, ← InfinitePlace.prod_eq_abs_norm]
    have each (w : InfinitePlace L) : w (ι m : L) ≤ (T^3)^2 := by
      rw [← product hp₀]
      change w ((plus p₀ : L)*(minus p₀ : L)) ≤ _
      rw [map_mul, sq]
      exact mul_le_mul (bounds hp₀ w).1 (bounds hp₀ w).2 (apply_nonneg ..) (by positivity)
    calc
      _ ≤ ∏ w : InfinitePlace L, ((T^3)^2)^w.mult :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun w _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (each w) _)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← pow_mul]
        exact pow_le_pow_right₀ (one_le_pow₀ hT₁) (by omega)
  have hh : 2 ≤ T^3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ T-2) (sq_nonneg T)]
  have target := count L hL (ι m) nonzero (T^3) hh hnorm
  have maps : Set.MapsTo plus S {x : 𝓞 L | x ∣ ι m ∧ ∀ w : InfinitePlace L, w (x : L) ≤ T^3} :=
    fun p hp ↦ ⟨⟨minus p,(product hp).symm⟩, fun w ↦ (bounds hp w).1⟩
  refine ⟨Set.Finite.of_injOn maps hinj target.1, (Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn plus maps hinj target.1)).trans (target.2.trans_eq ?_)⟩
  rw [← Real.rpow_natCast_mul hT₀, Nat.cast_ofNat, show 3*(ε/3) = ε by ring]

end DimensionGrowth
