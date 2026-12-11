/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightRectangle
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! After the rectangular and linear counts of the count for codimension-two spans of maximal
singular components, only ten original variables and a binary quadratic block can remain. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- An integral cubic has a monomial avoiding any prescribed variable.
In a normal weight frame at least two weights must therefore be at most 1/3. -/
theorem eightWeight_secondSmallest {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (weights : normalWeights G w) : w (Tuple.sort w 1) ≤ 1/3 := by
  classical
  let σ := Tuple.sort w
  have irr := geo.irreducible
  have avoid : ∃ a ∈ G.support, a (σ 0) = 0 := by
    by_contra! used
    have dvd : (X (σ 0) : Poly k 8) ∣ G := by
      rw [G.as_sum]
      exact Finset.dvd_sum fun a ha ↦ X_dvd_monomial.mpr (Or.inr (used a ha))
    obtain ⟨Q,eq⟩ := dvd
    have unit := (irr.isUnit_or_isUnit eq).resolve_left (by
      intro h
      have hzero := (isUnit_iff_totalDegree_of_isReduced.mp h).2
      simp at hzero)
    have nq : Q ≠ 0 := unit.ne_zero
    have d := geo.1.totalDegree irr.ne_zero
    rw [eq,totalDegree_mul_of_isDomain (X_ne_zero _) nq,totalDegree_X,
      (isUnit_iff_totalDegree_of_isReduced.mp unit).2] at d
    omega
  obtain ⟨a,ha,zero⟩ := avoid
  have degree : a.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact geo.1 (mem_support_iff.mp ha)
  obtain ⟨i,j,l,term⟩ := cubic_exponent_triple degree
  have lower (h : Fin 8) (ne : h ≠ σ 0) : w (σ 1) ≤ w h := by
    have diff : σ.symm h ≠ 0 := fun e ↦ ne ((σ.apply_symm_apply h).symm.trans (congrArg σ e))
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,σ] using
      Tuple.monotone_sort w (show (1:Fin 8) ≤ σ.symm h from Fin.pos_iff_ne_zero.mpr diff)
  have cost := weights.2 a ha
  have single (h : Fin 8) : (∑ j, ((Finsupp.single h 1 : Fin 8 →₀ ℕ) j:ℝ)*w j) = w h := by
    simp [Finsupp.single_apply]
  rw [term] at cost zero
  simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,single] at cost
  have misses : i ≠ σ 0 ∧ j ≠ σ 0 ∧ l ≠ σ 0 := by
    simpa [Finsupp.add_apply,Finsupp.single_apply,and_assoc] using zero
  change w (σ 1) ≤ 1/3
  linarith [lower i misses.1,lower j misses.2.1,lower l misses.2.2]

/-- The exact binary part left by the two uniform counts. The bound on
the last expression is the height budget for a rank-one binary pencil. -/
def eightWeightBinaryBlock {k : Type} [Field k] (G : Poly k 8) (w : Vec ℝ 8) : Prop :=
  let σ := Tuple.sort w
  let u := w ∘ σ
  let W := ∑ i, w i
  u 7 ≤ 1/2 ∧ W ≤ 3 ∧ 50/19 < W-2*u 0 ∧ u 1 ≤ 1/3 ∧ 1/3 < u 6 ∧
    G.degreeOf (σ 6) = 2 ∧ G.degreeOf (σ 7) = 2 ∧
    (∀ a ∈ G.support, a (σ 6)+a (σ 7) ≤ 2) ∧ W-u 7-u 6 ≤ 7/3 ∧
    W+1/2-u 7-u 6-u 0/2 ≤ 47/18

theorem eightWeight_binaryBlock_of_remaining {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (rank : effective G = 8) (weights : normalWeights G w)
    (light : w (Tuple.sort w 7) ≤ 1/2) (sum : (∑ i, w i) ≤ 3)
    (outside : 50/19 < (∑ i, w i)-2*w (Tuple.sort w 0))
    (linear : ∀ p, G.degreeOf p = 1 → 50/19 < ∑ j ∈ Finset.univ.erase p, w j) :
    eightWeightBinaryBlock G w := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let W := ∑ i, w i
  have sorted : Monotone u := Tuple.monotone_sort w
  have total : W = u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    dsimp only [W]; rw [← Equiv.sum_comp σ w]
    iterate 4 rw [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_four]; rfl
  change u 7 ≤ 1/2 at light
  change 50/19 < W-2*u 0 at outside
  change W ≤ 3 at sum
  have l0 : 0 ≤ u 0 := (weights.1 _).1
  have s1 : u 1 ≤ u 6 := sorted (by decide : (1:Fin 8) ≤ 6)
  have s2 : u 2 ≤ u 6 := sorted (by decide : (2:Fin 8) ≤ 6)
  have s3 : u 3 ≤ u 6 := sorted (by decide : (3:Fin 8) ≤ 6)
  have s4 : u 4 ≤ u 6 := sorted (by decide : (4:Fin 8) ≤ 6)
  have s5 : u 5 ≤ u 6 := sorted (by decide : (5:Fin 8) ≤ 6)
  have s7 : u 6 ≤ u 7 := sorted (by decide : (6:Fin 8) ≤ 7)
  have large : 1/3 < u 6 := by linarith
  have small : u 1 ≤ 1/3 := eightWeight_secondSmallest geo weights
  have binary (a) (ha : a ∈ G.support) : a (σ 6)+a (σ 7) ≤ 2 := by
    let v (i : Fin 8) := (a i:ℝ)*w i
    have pair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({σ 6,σ 7} : Finset (Fin 8)))
      (f := v) (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (weights.1 i).1)
    rw [Finset.sum_pair (σ.injective.ne (by decide))] at pair
    have both : ((a (σ 6):ℝ)+a (σ 7))*u 6 ≤ 1 := calc
      _ ≤ v (σ 6)+v (σ 7) := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left s7 (Nat.cast_nonneg _))
      _ ≤ _ := pair.trans (weights.2 a ha)
    by_contra! three
    have n3 : (3:ℝ) ≤ (a (σ 6):ℝ)+a (σ 7) := by exact_mod_cast three
    linarith [mul_le_mul_of_nonneg_right n3 (show 0 ≤ u 6 from (weights.1 _).1)]
  have deg (i : Fin 8) (hi : i = 6 ∨ i = 7) : G.degreeOf (σ i) = 2 := by
    have upper : G.degreeOf (σ i) ≤ 2 := degreeOf_le_iff.mpr fun a ha ↦ by
      rcases hi with rfl | rfl <;> have := binary a ha <;> omega
    have notLinear : G.degreeOf (σ i) ≠ 1 := by
      intro lone
      have h := linear (σ i) lone
      have erase : (∑ j ∈ Finset.univ.erase (σ i), w j)+u i = W := Finset.univ.sum_erase_add w (Finset.mem_univ _)
      rcases hi with rfl | rfl <;> linarith
    have pos := effective_degreeOf_pos rank (σ i)
    omega
  exact ⟨light,sum,outside,small,large,deg 6 (Or.inl rfl),deg 7 (Or.inr rfl),binary,by linarith,by linarith⟩

/-- The only unresolved family has exactly ten original coordinates. -/
def eightWeightTenBinary {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 10 :=
  fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
    shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧ eightWeightBinaryBlock G w

/-- With at least three long kernel directions, both alternatives in
`Claim.eightWeightAlternatives` are covered directly by LIN, RECT, and the sixfold estimate. -/
theorem eightWeightAlternatives_aboveTen (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (rect : Claim.rectangularCone) (six : Claim.cubicSixfolds)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (above : 11 ≤ n) (hA : 1 ≤ A) :
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
      quotientFrame F A G w ∧ let M := Finset.univ.sup' Finset.univ_nonempty w; let W := ∑ i,w i
      (1/2 < M ∧ W-M ≤ 5/2) ∨ (M ≤ 1/2 ∧ W ≤ 3)) := by
  classical
  have hn : 10 ≤ n := by omega
  have room : (3:ℝ) ≤ (n-8:ℕ) := by exact_mod_cast (show 3 ≤ n-8 by omega)
  have box := eightWeight_rectangular rect six lattice K n hn hA (by norm_num : (0:ℝ) ≤ 3)
    ((by norm_num : (19/25:ℝ)*3 ≤ 3).trans room)
  apply ((eightWeight_heavy boxes lattice lin K n A hn hA).union box).monoFamily
  rintro F B geo ⟨rank,_,height,free,G,w,frame,cases⟩
  rcases cases with h | ⟨_,sum⟩
  · exact Or.inl ⟨rank,height,free,G,w,frame,h⟩
  obtain ⟨p,_,least⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
  have nonneg : 0 ≤ w p := (frame.choose_spec.2.2.1.1 p).1
  exact Or.inr ⟨height,free,G,w,p,frame,fun i ↦ least _ (Finset.mem_univ i),by linarith⟩

/-- No hidden height or rank assumptions remain in the reduction to the
ten-variable binary block. In larger ambients every allowed weight frame is covered. -/
theorem eightWeightAlternatives_of_tenBinary (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (rect : Claim.rectangularCone) (six : Claim.cubicSixfolds)
    (ten : ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 1 ≤ A → withEpsilon K 10 (eightWeightTenBinary A)) :
    Claim.eightWeightAlternatives := by
  classical
  intro K _ _ n A hn hA
  by_cases above : 11 ≤ n
  · exact eightWeightAlternatives_aboveTen boxes lattice lin rect six K n A above hA
  have eq : n = 10 := by omega
  subst n
  have cost : (19/25:ℝ)*(50/19) ≤ (10-8:ℕ) := by norm_num
  have heavy := eightWeight_heavy boxes lattice lin K 10 A hn hA
  have linear := eightWeight_linearCoordinate boxes lattice lin K 10 hn hA (by norm_num : (0:ℝ) ≤ 50/19) cost
  have rectangle := eightWeight_rectangular rect six lattice K 10 hn hA (by norm_num : (0:ℝ) ≤ 50/19) cost
  apply (heavy.union (linear.union (rectangle.union (ten K A hA)))).monoFamily
  rintro F B geo ⟨rank,normal,height,free,G,w,frame,cases⟩
  rcases cases with h | ⟨light,sum⟩
  · exact Or.inl ⟨rank,height,free,G,w,frame,h⟩
  right
  by_cases affordable : ∃ p, G.degreeOf p = 1 ∧ (∑ j ∈ Finset.univ.erase p,w j) ≤ 50/19
  · obtain ⟨p,hp,budget⟩ := affordable
    exact Or.inl ⟨height,free,G,w,p,frame,hp,budget⟩
  right
  let σ := Tuple.sort w
  by_cases budget : (∑ i,w i)-2*w (σ 0) ≤ 50/19
  · refine Or.inl ⟨height,free,G,w,σ 0,frame,?_,budget⟩
    intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,σ] using Tuple.monotone_sort w (Fin.zero_le (σ.symm i))
  refine Or.inr ⟨rank,normal,height,free,G,w,frame,?_⟩
  obtain ⟨L,sur,values,weights,_,_⟩ := frame
  apply eightWeight_binaryBlock_of_remaining (surjectiveQuotient_geoForm L sur geo values)
    ((surjectiveQuotient_effective L sur values).symm.trans rank) weights
    ((Finset.le_sup' w (Finset.mem_univ (σ 7))).trans light) sum (lt_of_not_ge budget)
  exact fun p hp ↦ lt_of_not_ge (fun cap ↦ affordable ⟨p,hp,cap⟩)

end DimensionGrowth
