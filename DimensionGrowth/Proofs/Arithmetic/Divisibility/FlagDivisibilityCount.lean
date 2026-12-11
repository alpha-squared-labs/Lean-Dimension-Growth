/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityProjection
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDivisorGrid

/-! Count actual quotient-coordinate tuples by their nonzero linear
value and one numerator in the other columns. A root of the numerator
is retained and paid for in the same rectangular box. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- At fixed tail a linear value with nonzero pivot recovers the head. -/
theorem flagLinearValue_separates {k : Type} [Field k] {b : ℕ} (l : Module.Dual k (Vec k (b+1)))
    (pivot : l (Pi.single 0 1) ≠ 0) (w : Vec k b) : Function.Injective (fun t ↦ l (Fin.cons t w)) := by
  intro x y eq
  change l (Fin.cons x w) = l (Fin.cons y w) at eq
  have diff : Fin.cons x w-Fin.cons y w = (x-y) • Pi.single 0 1 := by
    funext i
    cases i using Fin.cases <;> simp
  have zero : l (Fin.cons x w-Fin.cons y w) = 0 := by rw [map_sub,eq,sub_self]
  rw [diff,map_smul,smul_eq_mul] at zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right pivot)

/-- In a rectangular flag chart the set of actual quotient values costs
one fewer original width, for arbitrary degree and fixed number field. -/
theorem flagDivisorRectangularCount (K : Type) [Field K] [NumberField K] (b d : ℕ) (A η : ℝ)
    (hA : 1 ≤ A) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ),
      ∀ (w : Vec ℝ (b+1)) (S : Set (Vec K (b+1))) (E : Poly K b) (l : Module.Dual K (Vec K (b+1))),
      (∀ i, 1 ≤ w i) → S ⊆ rectBox (fun i ↦ w i*B) → E ≠ 0 → E.totalDegree ≤ d → l (Pi.single 0 1) ≠ 0 →
      (∀ v ∈ rectBox (fun i ↦ w i.succ*B), HouseBound (eval v E) (B^A)) →
      (∀ z ∈ S, l z ≠ 0 ∧ HouseBound (l z) (B^A) ∧ IsIntegral ℤ (eval (Fin.tail z) E / l z)) →
      CardBound S (C*(∏ i, w i)*B^((b:ℝ)+η)) := by
  obtain ⟨N,hN,divisors⟩ := integralFieldDivisors K A η hA hη
  obtain ⟨G,hG,grid⟩ := rectangularFibre_count K b d
  refine ⟨G*(max 1 N),mul_pos (zero_lt_one.trans_le hG) (zero_lt_one.trans_le (le_max_left ..)),?_⟩
  intro B hB w S E l unit box nz deg pivot numerator points
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let T (i : Fin (b+1)) := w i*B
  let V := max 1 N*B^η
  have cap := grid S T B V bo (one_le_mul_of_one_le_of_one_le (le_max_left ..) (Real.one_le_rpow bo hη.le))
    (fun i ↦ le_mul_of_one_le_left bp.le (unit i)) box E nz deg (by
      intro v hv nv
      let f (x : K) := l (Fin.cons x v)
      have bound := divisors B hB (eval v E) nv (numerator v hv)
      have maps : Set.MapsTo f {x | Fin.cons x v ∈ S}
          {z : K | z ≠ 0 ∧ HouseBound z (B^A) ∧ IsIntegral ℤ (eval v E/z)} := by
        intro x hx
        simpa only [f,Set.mem_ofPred_eq,Fin.tail_cons] using points _ hx
      have inj := (flagLinearValue_separates l pivot v).injOn (s := {x | Fin.cons x v ∈ S})
      refine ⟨Set.Finite.of_injOn maps inj bound.1,((Nat.cast_le (α := ℝ)).mpr
        (Set.ncard_le_ncard_of_injOn f maps inj bound.1)).trans (bound.2.trans ?_)⟩
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))
  apply cap.weaken
  rw [Real.rpow_add bp,Real.rpow_natCast]
  simp only [T,V,Finset.prod_mul_distrib,Fin.prod_const,pow_succ]
  apply (div_le_iff₀ bp).mpr
  exact le_of_eq (by ring)

end DimensionGrowth
