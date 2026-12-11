/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveSquarePolarPlucker
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputHeight

/-! Fifth minors of the original Hessian on a space of codimension three.
The five output rows are measured together with the three normal rows. -/
@[expose] public noncomputable section
open Matrix Height Module
namespace DimensionGrowth.RankFiveSquarePolar

variable {k : Type} [Field k] {n : ℕ}

def firstTwo (W : Matrix (Fin 3) (Fin n) k) : Matrix (Fin 2) (Fin n) k :=
  W.submatrix Fin.castSucc id

theorem firstTwo_coordinates (W : Matrix (Fin 3) (Fin n) k) :
    rowMinor (firstTwo W) = binaryCoordinates (W 0) (W 1) := by
  funext d
  simp [rowMinor,firstTwo,Matrix.det_fin_two,binaryCoordinates,twoMinor]

theorem three_coordinates (W : Matrix (Fin 3) (Fin n) k) :
    rowMinor W = ternaryCoordinates (W 0) (W 1) (W 2) := by
  funext d
  simp [rowMinor,Matrix.det_fin_three,ternaryCoordinates,threeMinor,twoMinor]
  ring

def slots {ι : Type} (s : Fin 3 → ι) : Fin 5 → ι × ι :=
  ![(s 0,s 0),(s 0,s 1),(s 1,s 1),(s 0,s 2),(s 1,s 2)]

def hessianRows (F : Poly k n) (s : Fin 3 → Fin n) : Matrix (Fin 5) (Fin n) k :=
  .of fun j t ↦ hessian F (Pi.single (slots s j).2 1) (slots s j).1 t

/-- On each nested target chart the same change-of-rows identity holds
for every eight-column source minor, including repeated columns. -/
theorem hessianRows_minor {F : Poly k n} (hom : F.IsHomogeneous 3)
    (W : Matrix (Fin 3) (Fin n) k) (U : Matrix (Fin 5) (Fin n) k)
    (sur : Function.Surjective W.mulVec)
    (values : ∀ v, W *ᵥ v=0 → ∀ i j, hessian F v i j =
      quadrics (W 0) (W 1) (W 2) i j ⬝ᵥ (U *ᵥ v))
    (s : Fin 3 → Fin n) (d : Fin 3 ⊕ Fin 5 → Fin n) :
    rowMinor (fromRows W (hessianRows F s)) d =
      (nestedMinorMatrix (W 0) (W 1) (W 2) (s 0) (s 1) (s 2)).det * rowMinor (fromRows W U) d := by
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

/-- The five nested polar minors and every source minor of the full
frame have total height at most the original normal height times the
fifth power of the projective Hessian coefficient height. -/
theorem hessianRows_height [NumberField k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (W : Matrix (Fin 3) (Fin n) k) (U : Matrix (Fin 5) (Fin n) k)
    (sur : Function.Surjective W.mulVec)
    (nw : rowMinor W ≠ 0) (np : rowMinor (fromRows W U) ≠ 0)
    (nb : rowMinor (firstTwo W) ≠ 0)
    (values : ∀ v, W *ᵥ v=0 → ∀ i j, hessian F v i j =
      quadrics (W 0) (W 1) (W 2) i j ⬝ᵥ (U *ᵥ v)) :
    mulHeight (rowMinor (firstTwo W))^2 * mulHeight (rowMinor W) * mulHeight (rowMinor (fromRows W U)) ≤
      (9*40320:ℝ)^finrank ℚ k * mulHeight (fun t : Fin n × Fin n × Fin n ↦
        hessian F (Pi.single t.1 1) t.2.1 t.2.2)^5 := by
  classical
  let G (s : Fin 3 → Fin n) := (nestedMinorMatrix (W 0) (W 1) (W 2) (s 0) (s 1) (s 2)).det
  let P := rowMinor (fromRows W U)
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
      (cost : IsNonarchimedean v ∨ 40320 ≤ c) (s d) :
      v (G s * P d) ≤ c*(⨆ j, v (rowMinor W j))*(⨆ t, v (T t))^5 := by
    rw [←hessianRows_minor hom W U sur values s d]
    apply binaryRows_localMinor v hc (by norm_num [Nat.factorial]; exact cost) W _ nw
    intro i j
    exact Finite.le_ciSup (fun t ↦ v (T t)) ((slots s i).2,(slots s i).1,j)
  have nt : T≠0 := by
    intro zero
    obtain ⟨s,ns⟩ := Function.ne_iff.mp g
    let v := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have loc := localBound v (c:=40320) (by norm_num) (Or.inr le_rfl) s d
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,zero_pow (by decide : 5≠0),mul_zero] at loc
    exact (v.pos (mul_ne_zero ns nd)).not_ge loc
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nw
  obtain ⟨t,nt'⟩ := Function.ne_iff.mp nt
  let x (e : (Fin 3 → Fin n) × ((Fin 3 ⊕ Fin 5) → Fin n)) := G e.1*P e.2
  let z (e : (Fin 3 → Fin n) × (Fin n × Fin n × Fin n)) := rowMinor W e.1*(T^5) e.2
  have nt5 : T^5≠0 := fun zero ↦ pow_ne_zero 5 nt' (congrFun zero t)
  have nz : z≠0 := fun zero ↦ mul_ne_zero ni (pow_ne_zero 5 nt') (congrFun zero (i,t))
  have bounds (v : AbsoluteValue k ℝ) {c : ℝ} (unit : 1 ≤ c)
      (cost : IsNonarchimedean v ∨ 40320 ≤ c) (e) : v (x e) ≤ c*(⨆ j, v (z j)) := by
    obtain ⟨p,hp⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (rowMinor W j))
    obtain ⟨r,hr⟩ := exists_eq_ciSup_of_finite (f:=fun t ↦ v (T t))
    have loc := localBound v unit cost e.1 e.2
    rw [←hp,←hr,mul_assoc,← map_pow,← map_mul] at loc
    exact loc.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun j ↦ v (z j)) (p,r)) (zero_le_one.trans unit))
  have glob := height_of_placeBounds x nz (by norm_num : 1 ≤ (40320:ℝ))
    (fun v e ↦ bounds v (by norm_num) (Or.inr le_rfl) e)
    (fun v hv e ↦ by simpa only [one_mul] using bounds v le_rfl (Or.inl hv) e)
  rw [show x=_ from rfl,mulHeight_fun_mul_eq g np,show z=_ from rfl,mulHeight_fun_mul_eq nw nt5,
    mulHeight_pow,NumberField.totalWeight_eq_finrank] at glob
  apply (mul_le_mul_iff_left₀ (mulHeight_pos (rowMinor W))).mp
  calc
    _ = (mulHeight (rowMinor (firstTwo W))^2 * mulHeight (rowMinor W)^2) * mulHeight P := by ring
    _ ≤ (((3:ℝ)^finrank ℚ k)^2 * mulHeight G) * mulHeight P := mul_le_mul_of_nonneg_right f (mulHeight_pos _).le
    _ ≤ ((3:ℝ)^finrank ℚ k)^2 * ((40320:ℝ)^finrank ℚ k * (mulHeight (rowMinor W)*mulHeight T^5)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left glob (sq_nonneg _)
    _ = _ := by rw [mul_pow,show (9:ℝ) = 3^2 by norm_num,pow_right_comm (3:ℝ)]; ring

end DimensionGrowth.RankFiveSquarePolar
