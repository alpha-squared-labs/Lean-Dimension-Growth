/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! A nonzero equation on the parameter box saves the minimum side.
Over its complement a bound on the original-coordinate fibres instead
saves the full width of the chosen side. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem rectangularIntegralGrid (K : Type) [Field K] [NumberField K] {n : ℕ} (T : Vec ℝ n)
    (units : ∀ i, 1 ≤ T i) :
    let c := (3:ℝ)^finrank ℚ K
    CardBound (rectBox (K := K) T) (c^n * ∏ i, T i) ∧
      ∀ (E : Poly K n) (d : ℕ) (B : ℝ), E ≠ 0 → E.totalDegree ≤ d → 0 < B → (∀ i, B ≤ T i) →
        CardBound {y ∈ rectBox T | eval y E = 0} ((n:ℝ)*d*c^n*(∏ i, T i)/B) := by
  classical
  intro c
  have scalar (i) := integralWidth_card K (T i) (units i)
  let side (i) := (scalar i).1.toFinset
  have size (i) : ((side i).card:ℝ) ≤ c*T i := by
    simpa only [side,← Set.ncard_eq_toFinset_card] using (scalar i).2
  have box : rectBox (K := K) T = (Fintype.piFinset side : Set (Vec K n)) := by
    ext x
    simp [rectBox,side]
  have cardinal : CardBound (rectBox (K := K) T) (c^n*∏ i, T i) := by
    rw [box]
    refine ⟨Finset.finite_toSet _,?_⟩
    rw [Set.ncard_coe_finset,Fintype.card_piFinset,Nat.cast_prod]
    simpa [Finset.prod_mul_distrib] using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ Nat.cast_nonneg (side i).card) (fun i _ ↦ size i)
  refine ⟨cardinal,?_⟩
  intro E d B nz degree positive lower
  have sub : {y ∈ rectBox T | eval y E = 0} ⊆ {y | eval y E = 0} ∩ gridSet side := fun y h ↦
    ⟨h.2,fun i ↦ (scalar i).1.mem_toFinset.mpr (h.1 i)⟩
  have finite : ({y | eval y E = 0} ∩ gridSet side).Finite :=
    (Fintype.piFinset side).finite_toSet.subset fun y h ↦ Fintype.mem_piFinset.mpr h.2
  have cost := (Set.ncard_le_ncard sub finite).trans (hypersurfaceGrid_card E nz side)
  have one : 1 ≤ c := one_le_pow₀ (by norm_num)
  have nonneg (i) : 0 ≤ c*T i := mul_nonneg (zero_le_one.trans one) (zero_le_one.trans (units i))
  have omitSide (i : Fin n) : (∏ j ∈ Finset.univ.erase i, ((side j).card:ℝ)) ≤ (c^n*∏ j, T j)/B := by
    apply (le_div_iff₀ positive).mpr
    calc
      _ ≤ (∏ j ∈ Finset.univ.erase i, c*T j) * (c*T i) := mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ size j))
        ((lower i).trans (le_mul_of_one_le_left (positive.le.trans (lower i)) one)) positive.le
        (Finset.prod_nonneg fun j _ ↦ nonneg j)
      _ = _ := by rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i),Finset.prod_mul_distrib,Fin.prod_const]
  refine ⟨finite.subset sub,(Nat.cast_le.mpr cost).trans ?_⟩
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_prod]
  calc
    _ ≤ ∑ _i : Fin n, (d:ℝ)*((c^n*∏ j, T j)/B) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul (by exact_mod_cast (degreeOf_le_totalDegree E i).trans degree) (omitSide i)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem rectangularFibre_count (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (S : Set (Vec K (n+1))) (T : Vec ℝ (n+1)) (B V : ℝ), 1 ≤ B → 1 ≤ V →
      (∀ i, B ≤ T i) → S ⊆ rectBox T → ∀ E : Poly K n, E ≠ 0 → E.totalDegree ≤ d →
      (∀ y ∈ rectBox (T ∘ Fin.succ), eval y E ≠ 0 → CardBound {t : K | Fin.cons t y ∈ S} V) →
      CardBound S (C*V*(∏ i, T i)/B) := by
  classical
  let c := (3:ℝ)^finrank ℚ K
  let H := c^n
  let D := (n:ℝ)*d*c
  have co : 1 ≤ c := one_le_pow₀ (by norm_num)
  have ho : 1 ≤ H := one_le_pow₀ co
  have dp : 0 ≤ D := by dsimp [D,c]; positivity
  refine ⟨H*(1+D),one_le_mul_of_one_le_of_one_le ho (by linarith),?_⟩
  intro S T B V unit vunit lower inside E nz degree fibre
  let W := ∏ j : Fin n, T j.succ
  have positive := zero_lt_one.trans_le unit
  have tp (i) := positive.trans_le (lower i)
  have hp : 0 ≤ H := zero_le_one.trans ho
  have vp : 0 ≤ V := zero_le_one.trans vunit
  have wp : 0 ≤ W := Finset.prod_nonneg fun i _ ↦ (tp i.succ).le
  obtain ⟨grid,cut⟩ := rectangularIntegralGrid K (T ∘ Fin.succ) (fun i ↦ unit.trans (lower i.succ))
  let good := {y ∈ rectBox (T ∘ Fin.succ) | eval y E ≠ 0}
  let bad := {y ∈ rectBox (T ∘ Fin.succ) | eval y E = 0}
  have gc : CardBound good (H*W) := grid.subset fun _ h ↦ h.1
  have bc : CardBound bad ((n:ℝ)*d*H*W/B) := cut E d B nz degree positive (fun i ↦ lower i.succ)
  let pts (P : Set (Vec K n)) := {x ∈ S | Fin.tail x ∈ P}
  let slice (y : Vec K n) := {t : K | Fin.cons t y ∈ S}
  let lift (y : Vec K n) := (fun t : K ↦ (Fin.cons t y : Vec K (n+1))) '' slice y
  have cover (P) (x) (h : x ∈ pts P) : ∃ y : P, x ∈ lift y.val :=
    ⟨⟨Fin.tail x,h.2⟩,x 0,by simpa [slice] using h.1, Fin.cons_self_tail x⟩
  have liftBound (y) {u : ℝ} (h : CardBound (slice y) u) : CardBound (lift y) u :=
    ⟨h.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le h.1)).trans h.2⟩
  have goodPts := cardBound_of_set_cover gc (pts good) (fun y ↦ lift y.val) (cover good) (zero_le_one.trans vunit)
    (fun y ↦ liftBound y.val (fibre _ y.property.1 y.property.2))
  have head := integralWidth_card K (T 0) (unit.trans (lower 0))
  have badPts := cardBound_of_set_cover bc (pts bad) (fun y ↦ lift y.val) (cover bad)
    (mul_nonneg (zero_le_one.trans co) (tp 0).le) (fun y ↦ liftBound y.val (head.subset
      (fun t ht ↦ by change integralWidth t (T 0); simpa only [Fin.cons_zero] using inside ht 0)))
  have sub (x) (hx : x ∈ S) : x ∈ pts good ∪ pts bad := by
    have tail : Fin.tail x ∈ rectBox (T ∘ Fin.succ) := fun i ↦ inside hx i.succ
    by_cases h : eval (Fin.tail x) E = 0
    · exact Or.inr ⟨hx,tail,h⟩
    · exact Or.inl ⟨hx,tail,h⟩
  apply ((goodPts.union badPts).subset sub).weaken
  rw [Fin.prod_univ_succ]
  change H*W*V + (n*d*H*W/B)*(c*T 0) ≤ H*(1+D)*V*(T 0*W)/B
  apply (le_div_iff₀ positive).mpr
  calc
    _ = H*W*V*B + H*W*(T 0)*D := by dsimp [D]; field_simp
    _ ≤ H*W*V*(T 0) + H*W*(T 0)*D*V := add_le_add
      (mul_le_mul_of_nonneg_left (lower 0) (by positivity))
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg hp wp) (tp 0).le) dp) vunit)
    _ = _ := by ring

end DimensionGrowth
