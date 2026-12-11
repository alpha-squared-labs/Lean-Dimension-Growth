/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilTerms
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights

/-! On a fixed slope, clear its denominator before dividing. The normal
coordinate divides the nonzero binary initial form at the middle point,
also when the cubic vanishes identically and one power has been removed. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- Integral Taylor expansion with homogeneous slope coordinates. No
inverse of a slope coordinate occurs in the remainder. -/
theorem threeHeavy_pencilExpansion (G : Poly k 7) (σ : Equiv.Perm (Fin 7))
    (binary : threeHeavyBinarySystem G σ) (coeffs : ∀ m ∈ G.support, IsIntegral ℤ (G.coeff m))
    (α β l : k) (z : Vec k 7) (ha : IsIntegral ℤ α) (hb : IsIntegral ℤ β) (hl : IsIntegral ℤ l)
    (integral : ∀ i, IsIntegral ℤ (z i)) (first : z (σ 0) = α*l) (second : z (σ 1) = β*l) :
    let mid := z ∘ threeHeavyMiddle σ
    let P := threeHeavyPencilPart G σ
    ∃ r : k, IsIntegral ℤ r ∧ eval z G =
      eval mid (P 0 0) + l*(α*eval mid (P 1 0)+β*eval mid (P 0 1)) + l^2*r := by
  classical
  intro mid P
  let powMid (m : Fin 7 →₀ ℕ) := ∏ i : Fin 2, mid i ^ m (threeHeavyMiddle σ i)
  let powTop (m : Fin 7 →₀ ℕ) := ∏ i : Fin 3, z (σ (Fin.natAdd 4 i)) ^ m (σ (Fin.natAdd 4 i))
  let low (a b : ℕ) (m : Fin 7 →₀ ℕ) : k :=
    if m (σ 0) = a ∧ m (σ 1) = b then G.coeff m * powMid m else 0
  let high (m : Fin 7 →₀ ℕ) : k := if 2 ≤ threeHeavyOrder σ m then
    G.coeff m * α^(m (σ 0)) * β^(m (σ 1)) * l^(threeHeavyOrder σ m - 2) * powMid m * powTop m else 0
  have sumLow (a b) : eval mid (P a b) = ∑ m ∈ G.support, low a b m := by
    simp only [P,threeHeavyPencilPart,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with h <;> simp [low,h,eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      powMid,threeHeavyMiddleExponent]
  have ev (m : Fin 7 →₀ ℕ) : eval z (monomial m (G.coeff m)) =
      G.coeff m * α^(m (σ 0)) * β^(m (σ 1)) * l^(threeHeavyOrder σ m) * powMid m * powTop m := by
    rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      ← Equiv.prod_comp σ (fun i ↦ z i^m i),Fin.prod_univ_add (a := 4) (b := 3),Fin.prod_univ_four]
    simp only [threeHeavyOrder,powMid,Fin.prod_univ_two,powTop,Function.comp_apply,mid,threeHeavyMiddle,
      show (0:Fin 4).castAdd 3 = (0:Fin 7) from rfl,show (1:Fin 4).castAdd 3 = (1:Fin 7) from rfl,
      show (2:Fin 4).castAdd 3 = (2:Fin 7) from rfl,show (3:Fin 4).castAdd 3 = (3:Fin 7) from rfl,
      show Fin.natAdd 2 (0:Fin 2) = (2:Fin 4) from rfl,show Fin.natAdd 2 (1:Fin 2) = (3:Fin 4) from rfl,
      first,second,mul_pow,pow_add]
    ring
  have each (m) (hm : m ∈ G.support) : eval z (monomial m (G.coeff m)) =
      low 0 0 m + l*(α*low 1 0 m+β*low 0 1 m) + l^2*high m := by
    rw [ev]
    by_cases big : 2 ≤ threeHeavyOrder σ m
    · have a : ¬ (m (σ 0) = 0 ∧ m (σ 1) = 0) := by dsimp [threeHeavyOrder] at big; omega
      have b : ¬ (m (σ 0) = 1 ∧ m (σ 1) = 0) := by dsimp [threeHeavyOrder] at big; omega
      have c : ¬ (m (σ 0) = 0 ∧ m (σ 1) = 1) := by dsimp [threeHeavyOrder] at big; omega
      simp only [low,a,b,c,ite_false,high,big,ite_true,mul_zero,add_zero,zero_add]
      rw [show l^(threeHeavyOrder σ m) = l^2 * l^(threeHeavyOrder σ m-2) by
        rw [← pow_add, Nat.add_sub_of_le big]]
      ring
    · have small : threeHeavyOrder σ m ≤ 1 := by omega
      have top : powTop m = 1 := by simp [powTop,threeHeavy_lowTermSupport G σ binary m hm small]
      change m (σ 0)+m (σ 1) ≤ 1 at small
      rcases (show (m (σ 0) = 0 ∧ m (σ 1) = 0) ∨ (m (σ 0) = 1 ∧ m (σ 1) = 0) ∨
        (m (σ 0) = 0 ∧ m (σ 1) = 1) by omega) with h | h | h <;>
        simp [high,top,low,threeHeavyOrder,h.1,h.2] <;> ring
  refine ⟨∑ m ∈ G.support, high m,(integralClosure ℤ k).sum_mem (fun m hm ↦ ?_),?_⟩
  · by_cases big : 2 ≤ threeHeavyOrder σ m
    · simp only [high,big,ite_true]
      exact (((((coeffs m hm).mul (ha.pow _)).mul (hb.pow _)).mul (hl.pow _)).mul
        ((integralClosure ℤ k).prod_mem (fun i _ ↦ (integral _).pow _))).mul
        ((integralClosure ℤ k).prod_mem (fun i _ ↦ (integral _).pow _))
    · simp [high,big]
  · conv_lhs => rw [G.as_sum,map_sum]
    simp only [Finset.sum_congr rfl each,Finset.sum_add_distrib,← Finset.mul_sum,sumLow]

/-- The numerator on the retained member is homogeneous and nonzero.
For every integral point in that member its value, evaluated on the
denominator-cleared middle coordinates, is divisible by the original
nonzero normal coordinate in the ring of integers. -/
theorem threeHeavy_retainedDivisor (G : Poly k 7) (σ : Equiv.Perm (Fin 7)) (hom : G.IsHomogeneous 3)
    (rank : effective G = 7) (binary : threeHeavyBinarySystem G σ)
    (coeffs : ∀ m ∈ G.support, IsIntegral ℤ (G.coeff m)) :
    ∃ e : k, ∀ (α β : k), β ≠ 0 → α/β ≠ e → IsIntegral ℤ α → IsIntegral ℤ β →
      ∃ (d : ℕ) (Q : Poly k 2), (d = 2 ∨ d = 3) ∧ Q.IsHomogeneous d ∧ Q ≠ 0 ∧
        (Q = threeHeavyPencilPart G σ 0 0 ∨
          Q = α • threeHeavyPencilPart G σ 1 0 + β • threeHeavyPencilPart G σ 0 1) ∧
        (∀ m ∈ Q.support, IsIntegral ℤ (Q.coeff m)) ∧
        ∀ y : Vec k 7, (∀ i, IsIntegral ℤ (y i)) → eval y G = 0 →
          y (σ 1) ≠ 0 → β*y (σ 0) = α*y (σ 1) →
          IsIntegral ℤ (eval (β • (y ∘ threeHeavyMiddle σ)) Q / y (σ 1)) := by
  classical
  obtain ⟨e,retained⟩ := threeHeavy_retainedPencilTerm G σ hom rank binary
  refine ⟨e,?_⟩
  intro α β nz away ha hb
  let P := threeHeavyPencilPart G σ
  have hp (a b) (low : a+b ≤ 1) : (P a b).IsHomogeneous (3-(a+b)) :=
    threeHeavyPencilPart_homogeneous G σ hom binary low
  have integral (a b) (m) : IsIntegral ℤ ((P a b).coeff m) := by
    change IsIntegral ℤ ((threeHeavyPencilPart G σ a b).coeff m)
    rw [threeHeavyPencilPart,coeff_sum]
    apply (integralClosure ℤ k).sum_mem
    intro n hn
    split_ifs
    · rw [coeff_monomial]
      split_ifs
      · exact coeffs n hn
      · exact isIntegral_zero
    · exact isIntegral_zero
  let H := α • P 1 0 + β • P 0 1
  have qcf (m) : IsIntegral ℤ (H.coeff m) := by
    change IsIntegral ℤ (α*(P 1 0).coeff m+β*(P 0 1).coeff m)
    exact (ha.mul (integral 1 0 m)).add (hb.mul (integral 0 1 m))
  have value (x : Vec k 2) : eval x H = α*eval x (P 1 0)+β*eval x (P 0 1) := by simp [H,smul_eq_C_mul]
  have expansion (y : Vec k 7) (iy : ∀ i, IsIntegral ℤ (y i)) (on : eval y G = 0)
      (slope : β*y (σ 0) = α*y (σ 1)) :
      let x := β • (y ∘ threeHeavyMiddle σ)
      ∃ r : k, IsIntegral ℤ r ∧
        eval x (P 0 0) + y (σ 1)*eval x H + y (σ 1)^2*r = 0 := by
    intro x
    obtain ⟨r,ir,eq⟩ := threeHeavy_pencilExpansion G σ binary coeffs α β (y (σ 1)) (β • y) ha hb (iy _)
      (fun i ↦ hb.mul (iy i)) slope rfl
    refine ⟨r,ir,?_⟩
    rw [hom.eval_smul,on,mul_zero] at eq
    rw [value]
    exact eq.symm
  by_cases c : P 0 0 = 0
  · have nonzero : H ≠ 0 := by
      intro eq
      have n := (retained (α/β) away).resolve_left (not_not_intro c)
      apply n
      apply (smul_right_injective (Poly k 2) nz)
      simpa only [smul_add,smul_smul,mul_div_cancel₀ _ nz,smul_zero] using eq
    refine ⟨2,H,Or.inl rfl,?_,nonzero,Or.inr rfl,fun m _ ↦ qcf m,?_⟩
    · simpa only [H,smul_eq_C_mul] using ((hp 1 0 (by decide)).C_mul α).add ((hp 0 1 (by decide)).C_mul β)
    intro y iy on nl slope
    obtain ⟨r,ir,hr⟩ := expansion y iy on slope
    rw [c,map_zero,zero_add] at hr
    have eq : eval (β • (y ∘ threeHeavyMiddle σ)) H / y (σ 1) = -r := by
      apply (div_eq_iff nl).mpr
      apply (mul_left_cancel₀ nl)
      linear_combination hr
    exact eq ▸ ir.neg
  · refine ⟨3,P 0 0,Or.inr rfl,hp 0 0 (by decide),c,Or.inl rfl,fun m _ ↦ integral 0 0 m,?_⟩
    intro y iy on nl slope
    let x := β • (y ∘ threeHeavyMiddle σ)
    obtain ⟨r,ir,hr⟩ := expansion y iy on slope
    have ev : IsIntegral ℤ (eval x H) := by
      rw [H.as_sum,map_sum]
      apply (integralClosure ℤ k).sum_mem
      intro m _
      rw [eval_monomial]
      exact (qcf m).mul ((integralClosure ℤ k).prod_mem (fun i _ ↦ (hb.mul (iy _)).pow _))
    have eq : eval x (P 0 0) / y (σ 1) = -(eval x H + y (σ 1)*r) := by
      apply (div_eq_iff nl).mpr
      linear_combination hr
    rw [show β • (y ∘ threeHeavyMiddle σ) = x from rfl,eq]
    exact (ev.add ((iy _).mul ir)).neg

end DimensionGrowth
