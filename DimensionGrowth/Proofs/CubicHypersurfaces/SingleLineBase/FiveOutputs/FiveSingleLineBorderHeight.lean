/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveSquarePolarBorder

/-! Fifth Hessian minors for five ternary outputs on the kernel of four
normal coordinates. The extra normal row may occur in the residual cubic. -/
public noncomputable section
open Matrix Height Module
namespace DimensionGrowth.RankFiveSquarePolar
variable {k : Type} [Field k] {n : ℕ}

/-- The determinant of the change on the five lower rows uses only the
three active coordinates, while all four normal rows stay on top. -/
theorem fourNormalRows_minor {F : Poly k n} (hom : F.IsHomogeneous 3)
    (N : Matrix (Fin 4) (Fin n) k) (W : Matrix (Fin 3) (Fin n) k) (U : Matrix (Fin 5) (Fin n) k)
    (sur : Function.Surjective N.mulVec)
    (values : ∀ v, N *ᵥ v=0 → ∀ i j, hessian F v i j =
      quadrics (W 0) (W 1) (W 2) i j ⬝ᵥ (U *ᵥ v))
    (s : Fin 3 → Fin n) (d : Fin 4 ⊕ Fin 5 → Fin n) :
    rowMinor (fromRows N (hessianRows F s)) d =
      (nestedMinorMatrix (W 0) (W 1) (W 2) (s 0) (s 1) (s 2)).det * rowMinor (fromRows N U) d := by
  rw [← Matrix.det_transpose (nestedMinorMatrix (W 0) (W 1) (W 2) (s 0) (s 1) (s 2))]
  apply rowMinor_restrictedRows _ sur
  intro v hv
  funext i
  have raw : ((hessianRows F s) *ᵥ v) i = hessian F v (slots s i).1 (slots s i).2 := by
    change ((hessian F (Pi.single (slots s i).2 1) *ᵥ v) (slots s i).1) = _
    rw [cubicHessian_mul_swap hom,Matrix.mulVec_single_one]
    rfl
  rw [raw,values _ hv]
  fin_cases i <;> rfl

/-- Only the four-row normal height and the fifth power of the original
Hessian tensor height are charged in the bound for the nine-row frame. -/
theorem fourNormalRows_tensorHeight [NumberField k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (N : Matrix (Fin 4) (Fin n) k) (W : Matrix (Fin 3) (Fin n) k) (U : Matrix (Fin 5) (Fin n) k)
    (sur : Function.Surjective N.mulVec)
    (nn : rowMinor N ≠ 0) (nw : rowMinor W ≠ 0) (np : rowMinor (fromRows N U) ≠ 0)
    (nb : rowMinor (firstTwo W) ≠ 0)
    (values : ∀ v, N *ᵥ v=0 → ∀ i j, hessian F v i j =
      quadrics (W 0) (W 1) (W 2) i j ⬝ᵥ (U *ᵥ v)) :
    mulHeight (rowMinor (firstTwo W))^2 * mulHeight (rowMinor W)^2 * mulHeight (rowMinor (fromRows N U)) ≤
      (9*362880:ℝ)^finrank ℚ k * mulHeight (rowMinor N) * mulHeight (fun t : Fin n × Fin n × Fin n ↦
        hessian F (Pi.single t.1 1) t.2.1 t.2.2)^5 := by
  classical
  let G (s : Fin 3 → Fin n) := (nestedMinorMatrix (W 0) (W 1) (W 2) (s 0) (s 1) (s 2)).det
  let P := rowMinor (fromRows N U)
  let T (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  obtain ⟨d,nd⟩ := Function.ne_iff.mp np
  let _ : Nonempty (Fin n) := ⟨d (.inl 0)⟩
  have f := flag_height ((firstTwo_coordinates W) ▸ nb) ((three_coordinates W) ▸ nw)
  rw [←firstTwo_coordinates,←three_coordinates,NumberField.totalWeight_eq_finrank] at f
  change _ ≤ ((3:ℝ)^finrank ℚ k)^2 * mulHeight G at f
  have g : G ≠ 0 := by
    have nz := flag_ne_zero ((firstTwo_coordinates W) ▸ nb) ((three_coordinates W) ▸ nw)
    obtain ⟨s,hs⟩ := Function.ne_iff.mp nz
    intro zero
    have h : G s=0 := congrFun zero s
    dsimp only [G] at h
    rw [nestedMinor_det,mul_comm] at h
    exact pow_ne_zero 2 hs h
  have localBound (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c)
      (cost : IsNonarchimedean v ∨ 362880 ≤ c) (s d) :
      v (G s * P d) ≤ c*(⨆ j, v (rowMinor N j))*(⨆ t, v (T t))^5 := by
    rw [←fourNormalRows_minor hom N W U sur values s d]
    apply binaryRows_localMinor v hc (by norm_num [Nat.factorial]; exact cost) N _ nn
    intro i j
    exact Finite.le_ciSup (fun t ↦ v (T t)) ((slots s i).2,(slots s i).1,j)
  have nt : T≠0 := by
    intro zero
    obtain ⟨s,ns⟩ := Function.ne_iff.mp g
    let v := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have loc := localBound v (c:=362880) (by norm_num) (Or.inr le_rfl) s d
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,zero_pow (by decide : 5≠0),mul_zero] at loc
    exact (v.pos (mul_ne_zero ns nd)).not_ge loc
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nn
  obtain ⟨t,nt'⟩ := Function.ne_iff.mp nt
  let x (e : (Fin 3 → Fin n) × ((Fin 4 ⊕ Fin 5) → Fin n)) := G e.1*P e.2
  let z (e : (Fin 4 → Fin n) × (Fin n × Fin n × Fin n)) := rowMinor N e.1*(T^5) e.2
  have nt5 : T^5≠0 := fun zero ↦ pow_ne_zero 5 nt' (congrFun zero t)
  have nz : z≠0 := fun zero ↦ mul_ne_zero ni (pow_ne_zero 5 nt') (congrFun zero (i,t))
  have bounds (v : AbsoluteValue k ℝ) {c : ℝ} (unit : 1 ≤ c)
      (cost : IsNonarchimedean v ∨ 362880 ≤ c) (e) : v (x e) ≤ c*(⨆ j, v (z j)) := by
    obtain ⟨p,hp⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (rowMinor N j))
    obtain ⟨r,hr⟩ := exists_eq_ciSup_of_finite (f:=fun t ↦ v (T t))
    have loc := localBound v unit cost e.1 e.2
    rw [←hp,←hr,mul_assoc,← map_pow,← map_mul] at loc
    exact loc.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun j ↦ v (z j)) (p,r)) (zero_le_one.trans unit))
  have glob := height_of_placeBounds x nz (by norm_num : 1 ≤ (362880:ℝ))
    (fun v e ↦ bounds v (by norm_num) (Or.inr le_rfl) e)
    (fun v hv e ↦ by simpa only [one_mul] using bounds v le_rfl (Or.inl hv) e)
  rw [show x=_ from rfl,mulHeight_fun_mul_eq g np,show z=_ from rfl,mulHeight_fun_mul_eq nn nt5,
    mulHeight_pow,NumberField.totalWeight_eq_finrank] at glob
  calc
    _ ≤ (((3:ℝ)^finrank ℚ k)^2 * mulHeight G) * mulHeight P :=
      mul_le_mul_of_nonneg_right f (mulHeight_pos _).le
    _ ≤ ((3:ℝ)^finrank ℚ k)^2*((362880:ℝ)^finrank ℚ k*(mulHeight (rowMinor N)*mulHeight T^5)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left glob (sq_nonneg _)
    _ = _ := by rw [mul_pow,show (9:ℝ) = 3^2 by norm_num,pow_right_comm (3:ℝ)];ring

/-- The constant precedes the equations, coordinate frames and number
fields. A field enters only via its absolute degree. -/
theorem fourNormalRows_height (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (N : Matrix (Fin 4) (Fin n) k) (W : Matrix (Fin 3) (Fin n) k) (U : Matrix (Fin 5) (Fin n) k),
      F.IsHomogeneous 3 → Function.Surjective N.mulVec → rowMinor N ≠ 0 → rowMinor W ≠ 0 →
      rowMinor (fromRows N U) ≠ 0 → rowMinor (firstTwo W) ≠ 0 →
      (∀ v,N *ᵥ v=0 → ∀ i j,hessian F v i j=quadrics (W 0) (W 1) (W 2) i j ⬝ᵥ (U *ᵥ v)) →
      mulHeight (rowMinor (firstTwo W))^2 * mulHeight (rowMinor W)^2 * mulHeight (rowMinor (fromRows N U)) ≤
        C^finrank ℚ k * mulHeight (rowMinor N) * coeffHeight F^5 := by
  obtain ⟨b,hb,upper⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  refine ⟨(9*362880)*b^5,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb),?_⟩
  intro k _ _ F N W U hom sur nn nw np nb values
  have tensor := upper k F hom.totalDegree_le
  simp only [map_coordinateAxis] at tensor
  apply (fourNormalRows_tensorHeight hom N W U sur nn nw np nb values).trans
  calc
    _ ≤ (9*362880:ℝ)^finrank ℚ k * mulHeight (rowMinor N) * (b^finrank ℚ k * coeffHeight F)^5 := by
      gcongr
    _ = _ := by
      rw [mul_pow (b^finrank ℚ k),mul_pow ((9*362880):ℝ),pow_right_comm b]
      ring

end DimensionGrowth.RankFiveSquarePolar
