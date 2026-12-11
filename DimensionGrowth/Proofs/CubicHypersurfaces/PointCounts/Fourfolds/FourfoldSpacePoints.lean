/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldContainedSpaces
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
import Mathlib.Data.Set.Card.Arithmetic

/-! Rational points on the contained geometric three-spaces. A balanced
representative stays in the same geometric subspace, even when that
subspace has no field of definition chosen over the number field. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- For any extension of the number field, a geometric linear space of
vector dimension r contributes at most (C_K B)^r rational points. -/
theorem geometricLinearSpace_height_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (n : ℕ) (E : Type) [Field E] [Algebra K E] (W : Submodule E (Vec E n))
      (B : ℝ), 1 ≤ B → CardBound (atHeight {x : Point K n | extendVec (algebraMap K E) x.rep ∈ W} B)
        ((C*B)^finrank E W) := by
  classical
  obtain ⟨c, _, balanced⟩ := balancedRepresentative K
  let A := max 1 c
  let q := (3 : ℝ)^finrank ℚ K
  have hA : 1 ≤ A := le_max_left ..
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  refine ⟨q*A, one_le_mul_of_one_le_of_one_le hq hA, ?_⟩
  intro n E _ _ W B hB
  let ι := algebraMap K E
  let S := atHeight {x : Point K n | extendVec ι x.rep ∈ W} B
  have finite : S.Finite := atHeight_finite _ _
  let T := finite.toFinset
  choose a nz box using balanced n
  let z (x : Point K n) := a x • x.rep
  let g (x : Point K n) := extendVec ι (z x)
  have proj (x) : Projectivization.mk K (z x) (smul_ne_zero (nz x) x.rep_ne_zero) = x :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a x, rfl⟩).trans x.mk_rep
  have inj : Function.Injective g := by
    intro x y eq
    have h : z x = z y := funext fun j ↦ ι.injective (congrFun eq j)
    rw [← proj x, ← proj y]
    congr 1
  have hAB := one_le_mul_of_one_le_of_one_le hA hB
  obtain ⟨fin, num⟩ := integralWidth_card K (A*B) hAB
  let width := fin.toFinset.image ι
  have grid (i : Fin n) : T.image (fun x ↦ g x i) ⊆ width := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have xs := finite.mem_toFinset.mp hx
    exact Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr ⟨(box x).1 i, fun v ↦
      ((box x).2 i v).trans (mul_le_mul (le_max_right ..) xs.2 x.mulHeight_pos.le (zero_le_one.trans hA))⟩)
  have count := linearGrid_card W T g inj.injOn (fun x hx ↦ by
    have inside := (finite.mem_toFinset.mp hx).1
    have eq : g x = ι (a x) • extendVec ι x.rep := funext fun i ↦ map_mul ι _ _
    exact eq ▸ W.smul_mem _ inside) (one_le_mul_of_one_le_of_one_le hq hAB) (by
      intro i
      have le := (Finset.card_le_card (grid i)).trans Finset.card_image_le
      rw [← Set.ncard_eq_toFinset_card _ fin] at le
      exact (Nat.cast_le.mpr le).trans num)
  refine ⟨finite, ?_⟩
  simpa only [T, ← Set.ncard_eq_toFinset_card, mul_assoc] using count

/-- The point contribution of the exceptional three-spaces in a cubic fourfold, with a constant
chosen before the cubic, every geometric three-space, and the height. -/
theorem cubicFourfold_containedSpacePoints (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {x : Point K 6 | ∃ U ∈ fourfoldThreeSpaces F,
        extendVec (algebraMap K (Alg K)) x.rep ∈ U} B) (C*B^4) := by
  classical
  obtain ⟨D, hD, each⟩ := geometricLinearSpace_height_count K
  refine ⟨3465*D^4, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD), ?_⟩
  intro F hom irr rank sing B hB
  obtain ⟨finite, card⟩ := cubicFourfold_containedThreeSpaces hom irr rank sing
  let _ := finite.fintype
  let part (U : fourfoldThreeSpaces F) := atHeight {x : Point K 6 |
    extendVec (algebraMap K (Alg K)) x.rep ∈ U.val} B
  have bound (U : fourfoldThreeSpaces F) : CardBound (part U) ((D*B)^4) := by
    simpa only [part, U.property.1] using each 6 (Alg K) U.val B hB
  let S := atHeight {x : Point K 6 | ∃ U ∈ fourfoldThreeSpaces F, extendVec (algebraMap K (Alg K)) x.rep ∈ U} B
  have sub : S ⊆ ⋃ U, part U := by
    rintro x ⟨⟨U, hu, hx⟩, hb⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hu⟩, hx, hb⟩
  have fin := Set.finite_iUnion (fun U ↦ (bound U).1)
  refine ⟨fin.subset sub, ?_⟩
  calc
    (S.ncard : ℝ) ≤ ∑ U, ((part U).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub fin).trans (Set.ncard_iUnion_le_of_fintype part)
    _ ≤ ∑ _ : fourfoldThreeSpaces F, (D*B)^4 := Finset.sum_le_sum fun U _ ↦ (bound U).2
    _ = ((fourfoldThreeSpaces F).ncard : ℝ)*(D*B)^4 := by
      simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ ≤ (3465:ℝ)*(D*B)^4 := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by ring

end DimensionGrowth
