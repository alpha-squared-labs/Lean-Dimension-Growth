/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicCost
public import DimensionGrowth.Sharp.GoodSum
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import Mathlib.Tactic

/-! Use the rank-two lattice estimate with constant additive term.
Keep the 9/10 exponent for the higher curves in the auxiliary cut. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSurface

theorem quarticHigher (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M)  : ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 4) (T : ℝ), 2 ≤ T →
      ∀ Z : SurfaceCurveCover F T, (∑ i, (Z.degree i : ℝ)) ≤ M*T^(3/4:ℝ) →
      CardBound (atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T)
        (C*T^(17/10:ℝ)) := by
  classical
  obtain ⟨a,ha,curves⟩ := curveBounds K 3 (by decide)
  obtain ⟨L, hL, logs⟩ := logPower_height_bound 12 (by norm_num : (0:ℝ) < 1/256)
  let A := a*L*(128+M)
  have pA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*M, mul_pos pA hM, ?_⟩
  intro F T hT Z budget
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  let members (i : Fin Z.size) := atHeight {q ∈ idealPoints (Z.curve i) | 3 ≤ Z.degree i} T
  have per (i) : CardBound (members i) ((A*T^(9/10:ℝ))*(Z.degree i)) := by
    let δ : ℝ := Z.degree i
    by_cases hd : 3 ≤ Z.degree i
    · have three : (3:ℝ) ≤ δ := by dsimp [δ]; exact_mod_cast hd
      have pδ : 0 < δ := by linarith
      have base := (curves (Z.curve i) (Z.degree i) T (Z.prime i) (Z.dimDegree i) hT) (by omega)
      have logBound := logs T hT
      have reduced : CardBound (members i) (a*L*δ*(δ*T^(2/δ+1/256))) := by
        refine (base.subset (show members i ⊆ atHeight (idealPoints (Z.curve i)) T from
          fun _ h ↦ ⟨h.1.1,h.2⟩)).weaken ?_
        calc
          _ ≤ a*δ^2*T^(2/δ)*(L*T^(1/256:ℝ)) := mul_le_mul_of_nonneg_left logBound (by positivity)
          _ = _ := by rw [Real.rpow_add pt]; ring
      have exponent : δ*T^(2/δ+1/256) ≤ (128+M)*T^(9/10:ℝ) := by
        by_cases big : 128 ≤ δ
        · have den : 2/δ ≤ 1/64 := (div_le_iff₀ pδ).mpr (by linarith)
          have d := (Finset.single_le_sum (fun t _ ↦ Nat.cast_nonneg (Z.degree t)) (Finset.mem_univ i)).trans budget
          calc
            _ ≤ (M*T^(3/4:ℝ))*T^(1/64+1/256:ℝ) := mul_le_mul d
              (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity) (by positivity)
            _ = M*T^(3/4+(1/64+1/256):ℝ) := by rw [Real.rpow_add pt (3/4)]; ring
            _ ≤ _ := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
              (by positivity) (by positivity)
        · have den : 2/δ ≤ 2/3 := (div_le_iff₀ pδ).mpr (by linarith)
          exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity) (by positivity)
      exact reduced.weaken ((mul_le_mul_of_nonneg_left exponent (by positivity : 0 ≤ a*L*δ)).trans_eq
        (by change _ = (A*T^(9/10:ℝ))*δ; dsimp [A]; ring))
    · have empty : members i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hd h.1.2)
      rw [empty]; exact ⟨Set.finite_empty, by simp; positivity⟩
  let S := atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T
  have sub : S ⊆ ⋃ i, members i := by
    rintro q ⟨⟨i,hd,hq⟩,ht⟩; exact Set.mem_iUnion.mpr ⟨i,⟨hq,hd⟩,ht⟩
  have finite := Set.finite_iUnion (fun i ↦ (per i).1)
  refine ⟨finite.subset sub, ?_⟩
  calc
    (S.ncard:ℝ) ≤ ∑ i, ((members i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype members)
    _ ≤ ∑ i, (A*T^(9/10:ℝ))*(Z.degree i) := Finset.sum_le_sum fun i _ ↦ (per i).2
    _ ≤ (A*T^(9/10:ℝ))*(M*T^(3/4:ℝ)) := by rw [← Finset.mul_sum]; gcongr
    _ = (A*M)*T^(9/10+3/4:ℝ) := by rw [Real.rpow_add pt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity)

end DimensionGrowth.SharpSurface

namespace DimensionGrowth
open SharpCaps
def Claim.quarticLineCost : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F →
    ∀ B W : ℝ, 2 ≤ B → 0 < W → ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 W →
    ∀ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ linearDivisors F →
      CardBound {p ∈ S | ∃ U ∈ T, p ∈ linearPoints U}
       (C*((T.card:ℝ)*1+W*B))

theorem Result.quarticLineCost : Claim.quarticLineCost := by
  intro K _ _
  obtain ⟨c,one,linear⟩ := lineCount K 4
  obtain ⟨H,hH,heights⟩ := Result.quarticDivisors K 1
  have cp := one
  refine ⟨c+H+5*c*H,by positivity,?_⟩
  intro F geo B W hb hw S sub bound T incl
  obtain ⟨count,tail,total⟩ := heights _ LinearMap.id Function.injective_id F geo
  simp only [Submodule.map_id] at count tail total
  have bp := show 0 < B by linarith
  let X := B
  have xp : 0 < X := by dsimp [X]; positivity
  have sq : X^2 = B^2 := rfl
  let D := (X/W)^2
  have dp : 0 < D := by unfold D; positivity
  have root : Real.sqrt D = X/W := Real.sqrt_sq (by positivity)
  let P := T.filter fun U ↦ planeHeight U ≤ D
  let Q := T.filter fun U ↦ ¬planeHeight U ≤ D
  have num : (P.card:ℝ) ≤ H*(X/W) := by
    by_cases h : 1 ≤ D
    · rw [←root]
      have inside : ↑P ⊆ {U ∈ linearDivisors F | planeHeight U ≤ D} :=
        fun _ hu ↦ ⟨incl (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
      simpa using ((count D h).subset inside).2
    · have empty : P = ∅ := Finset.eq_empty_of_forall_notMem fun _ hu ↦
        h ((Height.one_le_mulHeight _).trans (Finset.mem_filter.mp hu).2)
      rw [empty,Finset.card_empty,Nat.cast_zero]
      positivity
  have qs : ∑ U ∈ Q, (planeHeight U)⁻¹ ≤ 5*H/(X/W) := by
    by_cases h : 1 ≤ D
    · rw [←root]
      exact (tail D h Q (fun U hu ↦
        ⟨incl (Finset.mem_filter.mp hu).1,lt_of_not_ge (Finset.mem_filter.mp hu).2⟩)).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · have y : X/W ≤ 1 := by rw [←root]; exact Real.sqrt_le_one.mpr (le_of_not_ge h)
      exact (total Q (fun _ hu ↦ incl (Finset.mem_filter.mp hu).1)).trans
        (le_div_self (by positivity) (by positivity) y)
  let f (U) := S ∩ linearPoints U
  have small := sumCover P f (fun _ ↦ W^2) fun U hu ↦
    bound U (incl (Finset.mem_filter.mp hu).1).1 (incl (Finset.mem_filter.mp hu).1).2
  have large := sumCover Q f (fun U ↦ c*(1+B^2/planeHeight U)) fun U hu ↦
    (linear U (incl (Finset.mem_filter.mp hu).1).1 B hb).subset (fun _ h ↦ ⟨h.2,(sub h.1).2⟩)
  have qn : (Q.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_filter_le ..)
  refine ((small.union large).subset ?_).weaken ?_
  · rintro p ⟨mem,U,hu,onU⟩
    by_cases low : planeHeight U ≤ D
    · exact Or.inl ⟨U,Finset.mem_filter.mpr ⟨hu,low⟩,mem,onU⟩
    · exact Or.inr ⟨U,Finset.mem_filter.mpr ⟨hu,low⟩,mem,onU⟩
  · simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    calc
      _ ≤ H*(X/W)*W^2+c*((T.card:ℝ)*1+B^2*(5*H/(X/W))) := by gcongr
      _ = c*((T.card:ℝ)*1)+(H+5*c*H)*(W*X) := by rw [←sq]; field_simp; ring
      _ ≤ _ := by
        change _ ≤ (c+H+5*c*H)*((T.card:ℝ)*1+W*X)
        rw [mul_add (c+H+5*c*H)]
        gcongr <;> nlinarith

end DimensionGrowth
