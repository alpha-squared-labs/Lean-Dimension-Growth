/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights

/-! Count plane slices in the original balanced box. The two pivot coordinates
of the parameter vanish, including for nonprimitive bounded plane directions. -/

@[expose] public noncomputable section
open NumberField
open scoped BigOperators

namespace DimensionGrowth.QuadricFrame

variable {k : Type*} [Field k] {n : ℕ} {F : Poly k n} (P : QuadricFrame F)

def pivotDet (i j : Fin n) := P.u i*P.v j - P.u j*P.v i
def planeX (i j : Fin n) (p : Vec k n) := p i*P.v j-p j*P.v i
def planeY (i j : Fin n) (p : Vec k n) := P.u i*p j-P.u j*p i

def planeParameter (i j : Fin n) (p : Vec k n) : Vec k n :=
  P.pivotDet i j • p - P.planeX i j p • P.u - P.planeY i j p • P.v

private theorem pivot_coordinates_zero (i j : Fin n) (p : Vec k n) :
    P.planeParameter i j p i = 0 ∧ P.planeParameter i j p j = 0 := by
  simp only [planeParameter, pivotDet, planeX, planeY, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem shift_of_parameter_eq {i j : Fin n} (d : P.pivotDet i j ≠ 0) {p q : Vec k n}
    (eq : P.planeParameter i j p = P.planeParameter i j q) :
    ∃ x y : k, p = q + x • P.u + y • P.v := by
  refine ⟨(P.planeX i j p-P.planeX i j q)/P.pivotDet i j,
    (P.planeY i j p-P.planeY i j q)/P.pivotDet i j, ?_⟩
  ext l
  apply mul_left_cancel₀ d
  have e := congrFun eq l
  simp only [planeParameter,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [d]
  linear_combination e

variable {K : Type} [Field K] [NumberField K] {G : Poly K n}

open scoped Classical in
/-- The implied constant is independent of the equation and of the choice
of the bounded plane. Each of the n−2 surviving coordinates still has
relative width at most 24^[K:ℚ] B. -/
theorem planeParameter_card (P : QuadricFrame G) {i j : Fin n} (hn : P.pivotDet i j ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) (Z : Finset (Vec K n)) (inBox : ∀ p ∈ Z, p ∈ integralBox K n B) :
    ((Z.image (P.planeParameter i j)).card : ℝ) ≤
      (3^(Module.finrank ℚ K)*24^(Module.finrank ℚ K))^n * B^(n-2) := by
  classical
  have hij : i ≠ j := by rintro rfl; exact hn (sub_self _)
  let r := Module.finrank ℚ K
  let R := B^((r:ℝ)⁻¹)
  have Rpos : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans hB) _
  have powR : R^r = B := Real.rpow_inv_natCast_pow (zero_le_one.trans hB) Module.finrank_pos.ne'
  have hr : r ≠ 0 := Module.finrank_pos.ne'
  have B' : 1 ≤ (24:ℝ)^r * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  have finite := integralWidth_card K ((24:ℝ)^r*B) B'
  let W := finite.1.toFinset
  let U := (Finset.univ.erase i).erase j
  let T := Z.image (P.planeParameter i j)
  let restrict (t : Vec K n) (l : U) := t l.val
  have house (p) (hp : p ∈ Z) (l) : HouseBound (P.planeParameter i j p l) (24*R) := by
    have hu := smallDirection_house (K := K) P.first
    have hv := smallDirection_house (K := K) P.second
    have hw (l) : HouseBound (p l) R := ⟨(inBox p hp).1 l, fun w ↦ le_of_pow_le_pow_left₀ hr Rpos
      (((inBox p hp).2 l w).trans_eq powR.symm)⟩
    have det := ((hu i).mul (hv j)).sub ((hu j).mul (hv i))
    have x := ((hw i).mul (hv j)).sub ((hw j).mul (hv i))
    have y := ((hu i).mul (hw j)).sub ((hu j).mul (hw i))
    have total := ((det.mul (hw l)).sub (x.mul (hu l))).sub (y.mul (hv l))
    exact total.mono (by linarith)
  have hcount : T.card ≤ (Fintype.piFinset (fun _ : U ↦ W)).card := by
    apply Finset.card_le_card_of_injOn restrict
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      apply Fintype.mem_piFinset.mpr
      intro l
      obtain ⟨int, absol⟩ := house p hp l.val
      apply finite.1.mem_toFinset.mpr
      refine ⟨int, fun w ↦ ?_⟩
      rw [← powR, ← mul_pow]
      exact pow_le_pow_left₀ (apply_nonneg ..) (absol w) _
    · intro t ht s hs e
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hs
      ext l
      by_cases hi : l = i
      · subst l
        rw [(P.pivot_coordinates_zero i j p).1,(P.pivot_coordinates_zero i j q).1]
      by_cases hj : l = j
      · subst l
        rw [(P.pivot_coordinates_zero i j p).2,(P.pivot_coordinates_zero i j q).2]
      exact congrFun e ⟨l, by simp [U,hi,hj]⟩
  have hU : Fintype.card U = n-2 := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [Fintype.card_coe, show U = (Finset.univ.erase i).erase j from rfl, Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [Fintype.card_piFinset] at hcount
  simp only [Finset.prod_const,Finset.card_univ,hU] at hcount
  have hc : (W.card : ℝ) ≤ 3^r * (24^r*B) := by
    simpa only [W,← Set.ncard_eq_toFinset_card _ finite.1] using finite.2
  calc
    _ ≤ (W.card : ℝ)^(n-2) := by exact_mod_cast hcount
    _ ≤ (3^r*24^r*B)^(n-2) := pow_le_pow_left₀ (Nat.cast_nonneg _) (hc.trans_eq (mul_assoc ..).symm) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) (Nat.sub_le n 2)) (by positivity)

end DimensionGrowth.QuadricFrame
