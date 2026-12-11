/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference

/-! The five displacement rows of the polar pencil estimates in singular codimension four on the
actual difference set. -/

public noncomputable section
open NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Overlapping row certificates suffice. Each off-diagonal displacement
is counted on the finite set occurring in differencing, at its original
width and at the same pair of prime ideals. -/
theorem fourPolarRows_nonzeroAverage {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (I J : Ideal (𝓞 K)) {B C η : ℝ} (bp : 0 < B) (cp : 0 ≤ C)
    (groups : Fin 5 → Set (Vec (𝓞 K) n))
    (cover : ∀ h ∈ shiftPool (K := K) n I B, h ≠ 0 → ∃ i, h ∈ groups i)
    (rows : ∀ i : Fin 5, CardBound (groups i)
      (C*(B^(1/5:ℝ))^((n:ℝ)-(![0,1,3,5,6] : Vec ℝ 5) i+η)) ∧
      ∀ h ∈ groups i, |corr F J B h| ≤ C*B^((n:ℝ)-(![16/5,3,13/5,11/5,2] : Vec ℝ 5) i+η))
    (D : Finset (Vec (𝓞 K) n)) (pool : (D : Set _) ⊆ shiftPool n I B)
    (nonzero : 0 ∉ D) :
    (∑ h ∈ D, |corr F J B h|)/(B^(1/5:ℝ))^n ≤ 5*C^2*B^((n:ℝ)-16/5+6*η/5) := by
  let L := B^(1/5:ℝ)
  let j := (![0,1,3,5,6] : Vec ℝ 5)
  let e := (![16/5,3,13/5,11/5,2] : Vec ℝ 5)
  let g h := |corr F J B h|
  let T (i : Fin 5) := D.filter (fun h ↦ h ∈ groups i)
  have budget (i : Fin 5) : e i + j i/5 = 16/5 := by fin_cases i <;> norm_num [e,j]
  have pay (i : Fin 5) : L^((n:ℝ)-j i+η)*B^((n:ℝ)-e i+η) =
      L^n*B^((n:ℝ)-16/5+6*η/5) := by
    dsimp only [L]
    rw [←Real.rpow_natCast (B^(1/5:ℝ)) n,←Real.rpow_mul bp.le,←Real.rpow_mul bp.le,
      ←Real.rpow_add bp,←Real.rpow_add bp]
    congr 1
    linarith [budget i]
  have each (i : Fin 5) : (∑ h ∈ T i, g h) ≤ C^2*B^((n:ℝ)-16/5+6*η/5)*L^n := by
    have subset : ((T i : Finset _) : Set _) ⊆ groups i := fun _ mem ↦ (Finset.mem_filter.mp mem).2
    have size := Set.ncard_le_ncard subset (rows i).1.1
    rw [Set.ncard_coe_finset] at size
    have card : ((T i).card:ℝ) ≤ C*L^((n:ℝ)-j i+η) := (Nat.cast_le.mpr size).trans (rows i).1.2
    calc
      _ ≤ ∑ _h ∈ T i, C*B^((n:ℝ)-e i+η) := Finset.sum_le_sum fun h hh ↦ (rows i).2 h (subset hh)
      _ = (T i).card*(C*B^((n:ℝ)-e i+η)) := by simp
      _ ≤ (C*L^((n:ℝ)-j i+η))*(C*B^((n:ℝ)-e i+η)) :=
        mul_le_mul_of_nonneg_right card (mul_nonneg cp (Real.rpow_nonneg bp.le _))
      _ = _ := by linear_combination C^2 * pay i
  have coverage (h) (hh : h ∈ D) : g h ≤ ∑ i : Fin 5, if h ∈ groups i then g h else 0 := by
    obtain ⟨i,hi⟩ := cover h (pool hh) (fun z ↦ nonzero (z ▸ hh))
    calc g h = (if h ∈ groups i then g h else 0) := (ite_eq_left hi).symm
         _ ≤ _ := Finset.single_le_sum (f := fun k : Fin 5 ↦ if h ∈ groups k then g h else 0)
           (fun _ _ ↦ ite_nonneg (abs_nonneg _) le_rfl)
           (Finset.mem_univ i)
  apply (div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos bp (1/5)) n)).mpr
  calc
    (∑ h ∈ D, g h) ≤ ∑ h ∈ D, ∑ i : Fin 5, if h ∈ groups i then g h else 0 :=
      Finset.sum_le_sum coverage
    _ = ∑ i, ∑ h ∈ T i, g h := by rw [Finset.sum_comm]; simp only [T,Finset.sum_filter]
    _ ≤ ∑ _i : Fin 5, C^2*B^((n:ℝ)-16/5+6*η/5)*L^n := Finset.sum_le_sum fun i _ ↦ each i
    _ = _ := by simp [L]; ring

end DimensionGrowth
