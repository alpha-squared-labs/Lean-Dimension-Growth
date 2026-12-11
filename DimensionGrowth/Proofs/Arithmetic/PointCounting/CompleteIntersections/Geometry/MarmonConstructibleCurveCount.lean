/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonConstructiblePlaneCurve
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRationalCoordinate
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCurveReduction

/-! Two-sided point counts on bounded geometrically irreducible constructible
curves in any affine space. The projection is selected over the original
finite field and its error counts geometric collisions over rational levels. -/

@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Marmon

private theorem image_without_parameters {K : Type} [Field K] {m n : ℕ} (S : Set (Vec K m))
    (P : Fin n → Poly K m) : parametrizedImage (a := 0) S P = (fun x i ↦ eval x (P i)) '' S := by
  have read (x : Vec K m) (t : Vec K 0) : Fin.append x t = x := funext (Fin.append_left _ _)
  ext z
  exact ⟨fun ⟨x,hx,t,h⟩ ↦ ⟨x,hx,by simpa only [read] using h⟩,
    fun ⟨x,hx,h⟩ ↦ ⟨x,hx,0,by simpa only [read] using h⟩⟩

private theorem maskedSum_one {k : Type} [Field k] [Fintype k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly k n) : topTwistMaskedSum S P (1 : AddChar k ℂ) = (({x | geomGrid S x} : Set _).ncard : ℂ) := by
  let R := univ.filter (fun x ↦ geomGrid S x)
  have pts : (R : Set _) = {x | geomGrid S x} := by ext; simp [R]
  rw [←pts, Set.ncard_coe_finset]
  simp [topTwistMaskedSum, phaseSum, R]

private theorem finiteProjection_count (n b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) (n+1))),
      complexity S b → topTwistGroundMask S → affineDim S = 1 → (vanishingIdeal (Alg k) S).IsPrime →
      (∀ y : Alg k, {x | x ∈ S ∧ x (Fin.last n) = y}.Finite) →
      |(({x | geomGrid S x} : Set _).ncard : ℝ) - residueSize k| ≤ C * √(residueSize k) := by
  obtain ⟨D, approx⟩ := curveProjection_uniform_error n b
  obtain ⟨B, complex⟩ := parametrizedImage_complexity (n+1) 0 2 b 1
  obtain ⟨A, ha, count⟩ := constructiblePlaneCurve_count B
  refine ⟨A+D, by positivity, fun k _ _ S cx stable dim prime finite ↦ ?_⟩
  obtain ⟨t, error⟩ := approx k S cx stable finite
  let z := algebraMap k (Alg k) t
  let U := curvePlaneProjection z '' S
  obtain ⟨P, low, image⟩ := projection_image S z
  have cu : complexity U B := by
    change complexity (curvePlaneProjection z '' S) B
    rw [image]
    exact complex (Alg k) S P cx low
  have pu : (vanishingIdeal (Alg k) U).IsPrime := by
    rw [show U = _ from image, image_without_parameters, polynomialImage_vanishingIdeal]
    exact prime.comap _
  have main := count k U cu (projection_stable S stable t) (projection_dimension S z dim finite) pu
  have err := error (1 : AddChar k ℂ)
  rw [maskedSum_one, maskedSum_one] at err
  let N := (({x | geomGrid S x} : Set _).ncard : ℝ)
  let M := (({x | geomGrid U x} : Set _).ncard : ℝ)
  have close : |N-M| ≤ (D : ℝ) := by
    rw [←Real.norm_eq_abs, ←Complex.norm_real]
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast, N, M] using err
  have scale := Real.one_le_sqrt.mpr (show 1 ≤ residueSize k by
    unfold residueSize
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos))
  calc
    |N-residueSize k| ≤ |N-M|+|M-residueSize k| := abs_sub_le ..
    _ ≤ D+A*√(residueSize k) := add_le_add close main
    _ ≤ (A+D)*√(residueSize k) := by
      rw [add_mul]
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) D) scale]

/-- Every finite field satisfies the same two-sided square-root error for
Galois-stable constructible curves of fixed complexity and ambient dimension
whose vanishing ideal over its algebraic closure is prime. -/
theorem constructibleCurve_count (n b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) n)),
      complexity S b → topTwistGroundMask S → affineDim S = 1 → (vanishingIdeal (Alg k) S).IsPrime →
      |(({x | geomGrid S x} : Set _).ncard : ℝ) - residueSize k| ≤ C * √(residueSize k) := by
  cases n with
  | zero =>
    refine ⟨0, le_rfl, fun k _ _ S _ _ dim _ ↦ ?_⟩
    have bound := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.toFinite S))
    rw [dim] at bound
    exact ((by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) bound).elim
  | succ n =>
    obtain ⟨B, complex⟩ := parametrizedImage_complexity (n+1) 0 (n+1) b 1
    obtain ⟨C, hc, count⟩ := finiteProjection_count n B
    refine ⟨C, hc, fun k _ _ S cx stable dim prime ↦ ?_⟩
    have inf : S.Infinite := fun finite ↦ by
      have bound := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
      rw [dim] at bound
      exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) bound
    obtain ⟨a, ha, a', ha', diff⟩ := inf.nontrivial
    obtain ⟨j, ne⟩ : ∃ j, a j ≠ a' j := Function.ne_iff.mp diff
    have fibres (y : Alg k) : {x | x ∈ S ∧ x j = y}.Finite := by
      by_contra infinite
      let U := {x | x ∈ S ∧ x j = y}
      have eq := infiniteSubset_dense_in_curve S U prime dim.le (fun _ h ↦ h.1) infinite
      have van : X j-MvPolynomial.C y ∈ vanishingIdeal (Alg k) U := fun x hx ↦ by
        change eval x (X j-MvPolynomial.C y) = 0
        simp [hx.2]
      rw [eq] at van
      exact ne ((by simpa [sub_eq_zero] using van a ha : a j = y).trans
        (by simpa [sub_eq_zero] using van a' ha' : a' j = y).symm)
    let e := Equiv.swap j (Fin.last n)
    let swap {K : Type} (x : Vec K (n+1)) := x ∘ e
    have twice {K : Type} (x : Vec K (n+1)) : swap (swap x) = x := funext fun i ↦ by simp [swap,e]
    let T := swap '' S
    have member (x : Vec (Alg k) (n+1)) : x ∈ T ↔ swap x ∈ S := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [twice] using hz
      · exact fun h ↦ ⟨_,h,twice x⟩
    let P : Fin (n+1) → Poly (Alg k) (n+1) := fun i ↦ X (e i)
    have image (Y : Set (Vec (Alg k) (n+1))) : parametrizedImage (a := 0) Y P = swap '' Y := by
      rw [image_without_parameters]
      congr 1
      exact funext fun x ↦ funext fun i ↦ eval_X _
    have back : swap '' T = S := by
      rw [show T = swap '' S from rfl, Set.image_image,
        show (fun x : Vec (Alg k) (n+1) ↦ swap (swap x)) = id from funext twice, Set.image_id]
    have ct : complexity T B := by
      change complexity (swap '' S) B
      rw [← image]
      exact complex (Alg k) S P cx (fun i ↦ by simp [P])
    have cap (Y : Set (Vec (Alg k) (n+1))) : affineDim (swap '' Y) ≤ affineDim Y := by
      simpa only [←image, Nat.cast_zero, add_zero] using (parametrizedImage_dimension (a := 0) Y P)
    have reverse := cap T
    rw [back] at reverse
    have dt : affineDim T = 1 := ((cap S).antisymm reverse).trans dim
    have pt : (vanishingIdeal (Alg k) T).IsPrime := by
      rw [show T = _ from (image S).symm, image_without_parameters, polynomialImage_vanishingIdeal]
      exact prime.comap _
    have st : topTwistGroundMask T := fun σ x ↦ (member _).trans ((stable σ (swap x)).trans (member x).symm)
    have ft (y : Alg k) : {x | x ∈ T ∧ x (Fin.last n) = y}.Finite := by
      apply ((fibres y).image swap).subset
      rintro x ⟨hx, hxlast⟩
      exact ⟨_, ⟨(member x).1 hx, by simpa [swap,e] using hxlast⟩, twice x⟩
    let R (Y : Set (Vec (Alg k) (n+1))) := {x : Vec k (n+1) | geomGrid Y x}
    have lift (x : Vec k (n+1)) : x ∈ R T ↔ swap x ∈ R S := member _
    let eqv : R S ≃ R T :=
      ⟨fun x ↦ ⟨swap x.val, (lift _).2 ((twice x.val).symm ▸ x.property)⟩,
       fun x ↦ ⟨swap x.val, (lift _).1 x.property⟩,
       fun x ↦ Subtype.ext (twice _),fun x ↦ Subtype.ext (twice _)⟩
    have same : (R S).ncard = (R T).ncard := by
      simpa only [Nat.card_coe_set_eq] using Nat.card_congr eqv
    change |((R S).ncard : ℝ) - residueSize k| ≤ _
    rw [same]
    exact count k T ct st dt pt ft

end DimensionGrowth.Marmon
