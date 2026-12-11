/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSchemePointCount
import Mathlib.FieldTheory.ChevalleyWarning

/-! Rational points on the arithmetic projective fibre when the sum of
the positive degrees is strictly smaller than the number of coordinates. -/

@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology

namespace DimensionGrowth.Marmon

/-- Chevalley–Warning produces a rational section of the actual
projective scheme for any system of homogeneous forms in this range. -/
theorem projectiveSection_of_degreeSum_lt {k : Type} [Field k] [Fintype k] {n r : ℕ}
    (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (pos : ∀ i, 0 < ds i) (bound : ∑ i, ds i < n) :
    Nonempty (EtaleSections (projectiveProjection k fs ds hom)) := by
  classical
  let V := {x : Fin n → k // ∀ i, eval x (fs i) = 0}
  have zeroMem (i : Fin r) : eval (0 : Fin n → k) (fs i) = 0 := by
    simpa only [zero_smul, zero_pow (pos i).ne', zero_mul] using
      (hom i).eval_smul (0 : k) (0 : Fin n → k)
  have dvd : ringChar k ∣ Nat.card V := by
    simpa only [← Nat.card_eq_fintype_card] using
      char_dvd_card_solutions_of_fintype_sum_lt (ringChar k) (f := fs)
        (by simpa only [Fintype.card_fin] using (Finset.sum_le_sum (fun i _ ↦ (hom i).totalDegree_le)).trans_lt bound)
  have second : ∃ x : V, x.val ≠ 0 := by
    by_contra! onlyZero
    let : Unique V := { default := ⟨0, zeroMem⟩, uniq := fun x ↦ Subtype.ext (onlyZero x) }
    rw [Nat.card_unique] at dvd
    exact (CharP.char_is_prime k _).not_dvd_one dvd
  obtain ⟨x, nonzero⟩ := second
  have point : (projectiveLocus fs).Nonempty :=
    ⟨Projectivization.mk k x.val nonzero, (projectiveLocus_mk_iff hom nonzero).2 x.property⟩
  apply (Nat.card_pos_iff.mp ?_).1
  rw [projectiveRationalSections_count fs ds hom]
  exact (Set.ncard_pos (Set.toFinite _)).mpr point

end DimensionGrowth.Marmon
