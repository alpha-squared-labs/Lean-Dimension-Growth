/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveSquarePolarMinor

/-! At each finite or infinite place, a maximal binary Plücker chart
extends to a ternary chart within a factor three. Consequently the nested
fifth minors detect both original relative Plücker heights. -/
@[expose] public noncomputable section
open Matrix Height AdmissibleAbsValues
open scoped Classical
namespace DimensionGrowth.RankFiveSquarePolar
variable {K ι : Type} [Field K] [Fintype ι]

def binaryCoordinates (a b : ι → K) (s : Fin 2 → ι) := twoMinor a b (s 0) (s 1)
def ternaryCoordinates (a b z : ι → K) (s : Fin 3 → ι) := threeMinor a b z (s 0) (s 1) (s 2)
def flagCoordinates (a b z : ι → K) (s : Fin 3 → ι) := twoMinor a b (s 0) (s 1) * ternaryCoordinates a b z s

omit [Fintype ι] in
theorem flag_ne_zero {a b z : ι → K} (P : binaryCoordinates a b ≠ 0) (D : ternaryCoordinates a b z ≠ 0) :
    flagCoordinates a b z ≠ 0 := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp P
  obtain ⟨d,hd⟩ := Function.ne_iff.mp D
  intro zero
  have ps : twoMinor a b (s 0) (s 1) ≠ 0 := hs
  have zs (x : ι) : threeMinor a b z (s 0) (s 1) x = 0 := by
    have eq := congrFun zero ![s 0,s 1,x]
    change twoMinor a b (s 0) (s 1)*threeMinor a b z (s 0) (s 1) x = 0 at eq
    exact (mul_eq_zero.mp eq).resolve_left ps
  apply mul_ne_zero ps hd
  change twoMinor a b (s 0) (s 1)*threeMinor a b z (d 0) (d 1) (d 2) = 0
  rw [exchange, zs, zs, zs]; ring

private theorem nested_place {a b z : ι → K} [Nonempty ι] (v : AbsoluteValue K ℝ)
    (s : Fin 2 → ι) (d : Fin 3 → ι) :
    let M := ⨆ q, v (flagCoordinates a b z q)
    v (binaryCoordinates a b s * ternaryCoordinates a b z d) ≤ 3*M ∧
    (IsNonarchimedean v → v (binaryCoordinates a b s * ternaryCoordinates a b z d) ≤ M) := by
  obtain ⟨q,hq⟩ := exists_eq_ciSup_of_finite (f := fun q ↦ v (binaryCoordinates a b q))
  let i := q 0
  let j := q 1
  let M := ⨆ f, v (flagCoordinates a b z f)
  have big (p : Fin 2 → ι) : v (binaryCoordinates a b p) ≤ v (twoMinor a b i j) :=
    (Finite.le_ciSup (fun p ↦ v (binaryCoordinates a b p)) p).trans_eq hq.symm
  have cross (l r x : ι) : v (twoMinor a b l r * threeMinor a b z i j x) ≤ M := by
    rw [map_mul]
    have eq : v (twoMinor a b i j) * v (threeMinor a b z i j x) ≤ M := by
      rw [← map_mul]
      exact Finite.le_ciSup (fun f ↦ v (flagCoordinates a b z f)) ![i,j,x]
    exact (mul_le_mul_of_nonneg_right (big ![l,r]) (v.nonneg _)).trans eq
  let x := twoMinor a b (d 0) (d 1) * threeMinor a b z i j (d 2)
  let y := twoMinor a b (d 0) (d 2) * threeMinor a b z i j (d 1)
  let u := twoMinor a b (d 1) (d 2) * threeMinor a b z i j (d 0)
  have bound : v (binaryCoordinates a b s * ternaryCoordinates a b z d) ≤ v (x - y + u) := by
    rw [← show twoMinor a b i j * ternaryCoordinates a b z d = x-y+u from exchange .., map_mul,map_mul]
    exact mul_le_mul_of_nonneg_right (big s) (v.nonneg _)
  have hx : v x ≤ M := cross _ _ _
  have hy : v y ≤ M := cross _ _ _
  have hu : v u ≤ M := cross _ _ _
  change _ ≤ 3*M ∧ (_ → _ ≤ M)
  constructor
  · have triangle : v (x-y) ≤ v x + v y := by
      simpa only [sub_eq_add_neg,AbsoluteValue.map_neg] using v.add_le x (-y)
    exact bound.trans ((v.add_le _ _).trans (by linarith))
  · intro hv
    have hxy : v (x-y) ≤ M := by
      rw [sub_eq_add_neg]
      exact (hv x (-y)).trans (max_le hx (by simpa only [AbsoluteValue.map_neg] using hy))
    exact bound.trans ((hv _ _).trans (max_le hxy hu))

/-- The cost of using nested fifth minors is at most nine per archimedean
weight, and exactly one at the finite places. -/
theorem flag_height [NumberField K] {a b z : ι → K} (P : binaryCoordinates a b ≠ 0)
    (D : ternaryCoordinates a b z ≠ 0) :
    mulHeight (binaryCoordinates a b)^2 * mulHeight (ternaryCoordinates a b z)^2 ≤
    ((3 : ℝ)^totalWeight K)^2 * mulHeight (fun s : Fin 3 → ι ↦ (nestedMinorMatrix a b z (s 0) (s 1) (s 2)).det) := by
  classical
  obtain ⟨i,_⟩ := Function.ne_iff.mp P
  let _ : Nonempty ι := ⟨i 0⟩
  have h := height_of_placeBounds (fun t : (Fin 2 → ι) × (Fin 3 → ι) ↦ binaryCoordinates a b t.1 * ternaryCoordinates a b z t.2)
    (flag_ne_zero P D) (by norm_num : 1 ≤ (3 : ℝ))
    (fun v t ↦ (nested_place v t.1 t.2).1) (fun v hv t ↦ (nested_place v t.1 t.2).2 hv)
  rw [mulHeight_fun_mul_eq P D] at h
  have eq : (fun s : Fin 3 → ι ↦ (nestedMinorMatrix a b z (s 0) (s 1) (s 2)).det) = (flagCoordinates a b z)^2 := by
    funext s; simp only [nestedMinor_det,Pi.pow_apply,flagCoordinates,ternaryCoordinates,mul_comm]
  rw [eq,mulHeight_pow,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (mulHeight_pos _).le (mulHeight_pos _).le) h 2

end DimensionGrowth.RankFiveSquarePolar
