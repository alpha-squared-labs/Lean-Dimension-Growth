/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularBandProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedRowSum
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! Sum the four disjoint amplitude classes of regular scalar pairs on the
original displacement and frequency grid. -/
public noncomputable section
open Matrix MvPolynomial Module Finset
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k] [Fintype k]

/-- Each scalar pair has one amplitude class, although the larger supports
used in projecting each exceptional class are allowed to overlap. -/
theorem fourBands_sumRows (b : ℕ) (A B : ℝ) (pos : 0≤A)
    (S : Fin 3 → Vec (Alg k) (9+9) → Set (Vec (Alg k) 2))
    (strata : ∀ i t : Fin 3,let V := {z | (S i z).Nonempty ∧ affineDim (S i z)=t.val}
      complexity V b ∧ codimAtLeast V (bandCodimension i t) ∧ ∀ z∈V,
        CardBound {s : Vec k 2 | geomGrid (S i z) s} (B*residueSize k^t.val))
    (T : Vec k (9+9) → Vec k 2 → ℂ) (classify : Vec k (9+9) → Vec k 2 → Option (Fin 3))
    (support : ∀ z s i,classify z s=some i → geomGrid (S i (extendVec (algebraMap k (Alg k)) z)) s)
    (amp : ∀ z s,‖T z s‖≤A*residueSize k^((classify z s).elim (5/2:ℝ) bandExponent)) :
    let D := A*max 0 B
    let L := 18+4*(18+max b 19)+4
    fitsFifth (n:=9) (fun z ↦ ∑ s,T z s) (A+D+D+D) (56+L+L+L) := by
  classical
  intro D L
  let part (i : Option (Fin 3)) (z : Vec k (9+9)) (s : Vec k 2) := if classify z s=i then T z s else 0
  have each (i z s) : ‖part i z s‖≤A*residueSize k^(i.elim (5/2:ℝ) bandExponent) := by
    by_cases use : classify z s=i
    · rw [show part i z s=T z s from ite_eq_left use,←use]
      exact amp z s
    · simp only [part,ite_eq_right use,norm_zero]
      exact mul_nonneg pos (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card k)) _)
  have ordinary := ordinaryPair_sumRows A (part none) (each none)
  have special (i : Fin 3) : fitsFifth (n:=9) (fun z ↦ ∑ s,part (some i) z s) D L := by
    apply scalarStratum_sumRows b (bandExponent i) (bandCodimension i) A B pos
      (fun t ↦ (bandBudget i t).1) (fun t ↦ (bandBudget i t).2) (S i) (strata i)
    · intro z s off
      exact ite_eq_right (fun same ↦ off (support z s i same))
    · exact each (some i)
  have dPos : 0≤D := mul_nonneg pos (le_max_left ..)
  have joined := fitsFifth_add (add_nonneg (add_nonneg pos dPos) dPos) dPos
    (fitsFifth_add (add_nonneg pos dPos) dPos (fitsFifth_add pos dPos ordinary (special 0)) (special 1)) (special 2)
  apply (congrArg (fun G : Vec k (9+9) → ℂ ↦ fitsFifth G (A+D+D+D) (56+L+L+L)) ?_).mpr joined
  funext z
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  cases h : classify z s with
  | none => simp [part,h]
  | some i => fin_cases i <;> simp [part,h]

end DimensionGrowth.NineRegular
