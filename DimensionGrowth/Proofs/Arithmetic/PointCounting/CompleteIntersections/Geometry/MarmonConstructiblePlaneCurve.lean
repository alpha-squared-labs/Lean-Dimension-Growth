/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHypersurfaceCount
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneComponents
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCurveDescent
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import StacksFrontier.RingTheory.Polynomial.StepanovBound

/-! Counting rational points of geometrically irreducible constructible
plane curves. The plane equation and its finite omitted set have bounds
depending only on the complexity of the original curve. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Marmon

private theorem factorInPrime {K : Type} [Field K] {I : Ideal (Poly K 2)} (prime : I.IsPrime)
    (F : Poly K 2) : F ≠ 0 → F ∈ I → ∃ G, Irreducible G ∧ G ∈ I ∧ G ∣ F := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => exact fun _ h ↦ (prime.ne_top (I.eq_top_of_isUnit_mem h hu)).elim
  | mul a i ha hi ih =>
    intro _ h
    rcases prime.mem_or_mem h with h | h
    · exact ⟨i,hi,h,dvd_mul_right ..⟩
    · obtain ⟨G, irr, inside, div⟩ := ih ha h
      exact ⟨G,irr,inside,dvd_mul_of_dvd_right div i⟩

/-- An infinite geometrically irreducible ground-stable plane curve of
complexity b is cofinite in the zero set of an absolutely irreducible
ground-field polynomial of degree at most b². -/
theorem constructiblePlaneCurve_groundEquation {k : Type} [Field k] [Fintype k] {b : ℕ}
    (S : Set (Vec (Alg k) 2)) (cx : complexity S b) (stable : topTwistGroundMask S)
    (dim : affineDim S = 1) (prime : (vanishingIdeal (Alg k) S).IsPrime) :
    ∃ G : Poly k 2, Irreducible (geometric G) ∧ G.totalDegree ≤ b*b ∧
      S ⊆ affinePlaneZeros (geometric G) ∧ (affinePlaneZeros (geometric G) \ S).Finite := by
  have inf : S.Infinite := fun finite ↦ by
    have bound := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
    rw [dim] at bound
    exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) bound
  obtain ⟨F, nz, deg, van⟩ := bounded_equation_of_dim_lt S cx
    (dimAtMost_of_affineDim_le (d := 1) S (by simpa using dim.le)) (by decide)
  obtain ⟨A, irr, sub, div⟩ := factorInPrime prime F nz van
  have low := (totalDegree_le_of_dvd_of_isDomain div nz).trans deg
  rcases planeEquation_frobeniusAlternative A irr low with ⟨G, ig, dg, eq⟩ | ⟨Q, _, _, proper, moves⟩
  · have incl : S ⊆ affinePlaneZeros (geometric G) := fun x hx ↦ (eq x).2 (sub x hx)
    exact ⟨G, ig, dg, incl, (planeCurve_constructible_finite_or_cofinite ig S cx incl).resolve_left inf⟩
  · let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
    apply (inf ((planeCurve_properCut_finite irr proper).subset ?_)).elim
    intro x hx
    have back : extendVec σ.toRingHom (extendVec σ.symm.toRingHom x) = x :=
      funext fun i ↦ σ.apply_symm_apply (x i)
    exact ⟨sub x hx, back ▸ moves _ (sub _ ((stable σ.symm x).2 hx))⟩

private theorem groundPlaneCount (d : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 2),
      F.totalDegree ≤ d → Irreducible (geometric F) →
      |(({x | eval x F = 0} : Set _).ncard : ℝ) - residueSize k| ≤ C*√(residueSize k) := by
  let I := {i : Fin (d+1) // 2 ≤ i.val}
  choose c hc count using fun i : I ↦ integralAffineHypersurface_count 0 i.val.val i.property
  obtain ⟨a, lower⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible.{0} d
  let C := |a| + ∑ i, c i
  have sumNonneg := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hc i)
  have hC : 0 ≤ C := add_nonneg (abs_nonneg a) sumNonneg
  refine ⟨C, hC, fun k _ _ F deg irr ↦ ?_⟩
  by_cases high : 2 ≤ F.totalDegree
  · let i : I := ⟨⟨F.totalDegree, by omega⟩, high⟩
    have main := count i k F rfl irr
    have cap : c i ≤ C := (Finset.single_le_sum (f := c) (fun j _ ↦ hc j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg a))
    simpa using main.trans (by simpa using mul_le_mul_of_nonneg_right cap (Real.sqrt_nonneg (residueSize k)))
  · have lo := lower k F deg irr
    have up := finiteFieldPolynomial_zeroCard (n := 1) F (irreducible_of_geometric irr).ne_zero
    have le : ({x | eval x F = 0} : Set _).ncard ≤ Fintype.card k := by
      simpa using up.trans (Nat.mul_le_mul_right _ (by omega : F.totalDegree ≤ 1))
    change (residueSize k) - a*√(residueSize k) ≤ _ at lo
    have aC : a ≤ C := (le_abs_self a).trans (le_add_of_nonneg_right sumNonneg)
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_right aC (Real.sqrt_nonneg (residueSize k))]
    · have realLe : (({x | eval x F = 0} : Set _).ncard : ℝ) ≤ residueSize k := by
        change _ ≤ (Fintype.card k : ℝ)
        exact_mod_cast le
      linarith [mul_nonneg hC (Real.sqrt_nonneg (residueSize k))]

/-- Uniform two-sided Lang–Weil on constructible plane curves, including
singular curves and every finite characteristic. -/
theorem constructiblePlaneCurve_count (b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) 2)),
      complexity S b → topTwistGroundMask S → affineDim S = 1 → (vanishingIdeal (Alg k) S).IsPrime →
      |(({x | geomGrid S x} : Set _).ncard : ℝ) - residueSize k| ≤ C*√(residueSize k) := by
  let d := b*b
  let z := 2+(d+1)+1
  obtain ⟨A, ha, count⟩ := groundPlaneCount d
  obtain ⟨c, comp⟩ := constructibleComplement_bound 2 b
  obtain ⟨E, he, bound⟩ := finiteConstructible_card (z+c+z*c) 2
  refine ⟨A+E, by linarith, fun k _ _ S cx stable dim prime ↦ ?_⟩
  obtain ⟨G, ig, dg, sub, finite⟩ := constructiblePlaneCurve_groundEquation S cx stable dim prime
  let Z := affinePlaneZeros (geometric G)
  let R (T : Set (Vec (Alg k) 2)) := {x : Vec k 2 | geomGrid T x}
  have degree : (geometric G).totalDegree ≤ d := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using dg
  have error := (bound (Alg k) (Z \ S) ((affinePlaneZeros_complexity degree).inter (comp _ S cx)) finite).2
  have inc : R S ⊆ R Z := fun _ hx ↦ sub hx
  have countMiss : (R (Z \ S)).ncard ≤ (Z \ S).ncard :=
    Set.ncard_le_ncard_of_injOn (extendVec (algebraMap k (Alg k))) (fun _ hx ↦ hx)
      (fun x _ y _ eq ↦ funext fun i ↦ (algebraMap k (Alg k)).injective (congrFun eq i)) finite
  have split : R Z = R S ∪ R (Z \ S) := by
    ext x
    change _ ↔ geomGrid S x ∨ geomGrid Z x ∧ ¬ geomGrid S x
    exact ⟨fun hx ↦ or_iff_not_imp_left.mpr fun ns ↦ ⟨hx,ns⟩, fun h ↦ h.elim (fun s ↦ sub s) And.left⟩
  have above : (R Z).ncard ≤ (R S).ncard + (R (Z \ S)).ncard := split ▸ Set.ncard_union_le _ _
  have grid : R Z = {x | eval x G = 0} := by
    ext x
    change eval ((algebraMap k (Alg k)) ∘ x) (map (algebraMap k (Alg k)) G) = 0 ↔ eval x G = 0
    rw [←MvPolynomial.map_eval (algebraMap k (Alg k)) x G, map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
  have main := count k G dg ig
  rw [←grid] at main
  have m := abs_le.mp main
  have upper : ((R S).ncard : ℝ) ≤ (R Z).ncard := by exact_mod_cast Set.ncard_le_ncard inc
  have lower : ((R Z).ncard : ℝ) ≤ (R S).ncard + (R (Z \ S)).ncard := by exact_mod_cast above
  have small := (Nat.cast_le (α := ℝ).mpr countMiss).trans error
  have scale := Real.one_le_sqrt.mpr (show 1 ≤ residueSize k by
    unfold residueSize
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos))
  have nonneg : 0 ≤ E := zero_le_one.trans he
  change |((R S).ncard : ℝ) - residueSize k| ≤ _
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith [le_mul_of_one_le_right nonneg scale], by linarith [mul_nonneg nonneg (Real.sqrt_nonneg (residueSize k))]⟩

end DimensionGrowth.Marmon
