/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests

/-! In complementary pivot charts the normal matrix is the negative
transpose of the section matrix. This transfers the codimension saving
to frames of two normals in the original coefficient lattice. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Matrix BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

def dualChartCoordinates (W : Vec k (r*s)) : Vec k (s*r) :=
  fun i ↦ let j := finProdFinEquiv.symm i; -W (finProdFinEquiv (j.2,j.1))

theorem dualChartCoordinates_involutive (W : Vec k (r*s)) :
    dualChartCoordinates (dualChartCoordinates W) = W := by
  funext i
  obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [dualChartCoordinates]

private theorem chartPairing (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (y z : Vec k n) (hz : z ∈ chartSection e W) :
    y ⬝ᵥ z = ∑ i, (y (e (.inl i)) + ∑ j, y (e (.inr j)) * W (finProdFinEquiv (i,j))) * z (e (.inl i)) := by
  rw [dotProduct, ← e.sum_comp (fun j ↦ y j * z j), Fintype.sum_sum_type]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  calc
    _ = ∑ j, ∑ i, y (e (.inr j)) * (z (e (.inl i)) * W (finProdFinEquiv (i,j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hz j, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem coordinateAnnihilator_chart (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (U : Submodule k (Vec k n)) (chart : (U : Set _) = chartSection e W) :
    (coordinateAnnihilator U : Set _) = chartSection ((Equiv.sumComm _ _).trans e) (dualChartCoordinates W) := by
  ext y
  let a (i : Fin r) := y (e (.inl i)) + ∑ j, y (e (.inr j)) * W (finProdFinEquiv (i,j))
  have eq : y ∈ chartSection ((Equiv.sumComm _ _).trans e) (dualChartCoordinates W) ↔ ∀ i, a i = 0 := by
    apply forall_congr'
    intro i
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
      dualChartCoordinates, Equiv.symm_apply_apply, mul_neg, Finset.sum_neg_distrib, a]
    constructor <;> intro h <;> linear_combination -h
  rw [SetLike.mem_coe, mem_coordinateAnnihilator, eq]
  constructor
  · intro orth i
    let h : Vec k r := Pi.single i 1
    let z := chartVector e h (h ᵥ* entryMatrix W)
    have hz : z ∈ chartSection e W := chartVector_mem e W h
    have paired := chartPairing e W y z hz
    have hzU : z ∈ (U : Set _) := by rwa [chart]
    rw [orth z hzU] at paired
    change 0 = ∑ j, a j * z (e (.inl j)) at paired
    simpa [z, chartVector, h, Pi.single_apply] using paired.symm
  · intro zero z hz
    have paired := chartPairing e W y z (chart ▸ hz)
    change y ⬝ᵥ z = ∑ i, a i * z (e (.inl i)) at paired
    simpa [zero] using paired

private def dualPolys (k : Type) [Field k] (r s : ℕ) : Fin (s*r) → Poly k (r*s+0) :=
  fun i ↦ let j := finProdFinEquiv.symm i; -X ((finProdFinEquiv (j.2,j.1)).castAdd 0)

/-- Negative transposition preserves dimension and gives a uniform
presentation of the image of each constructible chart locus. -/
theorem dualChart_image_bound (r s b : ℕ) : ∃ D, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (Z : Set (Vec k (r*s))) (d : ℕ), complexity Z b → dimAtMost Z d →
    complexity (dualChartCoordinates '' Z) D ∧ dimAtMost (dualChartCoordinates '' Z) d := by
  obtain ⟨D, cover⟩ := parametrizedImage_complexity (r*s) 0 (s*r) b 1
  refine ⟨D, ?_⟩
  intro k _ _ Z d comp dim
  have val (w : Vec k (r*s)) (t : Vec k 0) :
      (fun i ↦ eval (Fin.append w t) (dualPolys k r s i)) = dualChartCoordinates w := by
    funext i
    simp only [dualPolys, dualChartCoordinates, map_neg, eval_X, Fin.append_left]
  have image : dualChartCoordinates '' Z = parametrizedImage Z (dualPolys k r s) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, Fin.elim0, val ..⟩
    · rintro ⟨w, hw, t, rfl⟩
      exact ⟨w, hw, (val w t).symm⟩
  rw [image]
  refine ⟨cover k Z _ comp (fun _ ↦ by simp [dualPolys]), dimAtMost_of_affineDim_le _ ?_⟩
  have h := parametrizedImage_dimension Z (dualPolys k r s)
  rw [Nat.cast_zero, add_zero] at h
  exact h.trans (affineDim_le_of_dimAtMost dim)

/-- For two normals of widths A ≤ A', the two powers of A furnished by
codimension two cancel the two powers in the frame count. Only the
product AA' occurs in the resulting bound on four-dimensional spaces. -/
theorem grassmannTwoNormals_count (K : Type) [Field K] [NumberField K] (b : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (T : Set (Submodule K (Vec K 6)))
      (Z : (Fin 4 ⊕ Fin 2 ≃ Fin 6) → Set (Vec (Alg K) 8)) (L : Fin 2 → ℝ),
      1 ≤ L 0 → L 0 ≤ L 1 → (∀ e, complexity (Z e) b ∧ dimAtMost (Z e) 6) →
      (∀ U ∈ T, ∃ z : Fin 2 → Vec K 6, LinearIndependent K z ∧
        Submodule.span K (Set.range z) = coordinateAnnihilator U ∧ ∀ i, z i ∈ integralBox K 6 (L i)) →
      (∀ U ∈ T, ∀ e W, (baseSpace U : Set _) = chartSection e W → W ∈ Z e) →
      CardBound T (C * (L 0 * L 1)^5) := by
  classical
  obtain ⟨D, transfer⟩ := dualChart_image_bound 4 2 b
  obtain ⟨C, hc, count⟩ := grassmannChart_count K D 1 4 5 rfl
  refine ⟨C, hc, ?_⟩
  intro T Z L hL le charts normals cover
  let Y (e : Fin 2 ⊕ Fin 4 ≃ Fin 6) := dualChartCoordinates (r := 4) (s := 2) '' Z ((Equiv.sumComm _ _).trans e)
  have counts := count (coordinateAnnihilator '' T) Y 2 L (by decide) hL
    (fun i ↦ by fin_cases i <;> first | exact le_rfl | exact le)
    (fun e ↦ transfer (Alg K) _ 6 (charts _).1 (charts _).2) ?_ ?_
  · have inj : Function.Injective (coordinateAnnihilator (k := K) (n := 6)) := fun U V eq ↦ by
      simpa only [coordinateAnnihilator_involutive] using congrArg coordinateAnnihilator eq
    change CardBound _ (C * (∏ i : Fin 2, L i)^5 * L 0^2 / L 0^2) at counts
    refine ⟨Set.Finite.of_finite_image counts.1 inj.injOn, ?_⟩
    have nonzero : L 0 ≠ 0 := by linarith
    simpa only [Set.ncard_image_of_injective _ inj, Fin.prod_univ_two, mul_div_cancel_right₀ _ (pow_ne_zero _ nonzero)]
      using counts.2
  · rintro _ ⟨U, hU, rfl⟩
    exact normals U hU
  · rintro z _ ⟨U, hU, span⟩ e hp
    let W := grassmannChartCoordinates e ((Matrix.of z).map (algebraMap K (Alg K)))
    have chart : (baseSpace (coordinateAnnihilator U) : Set _) = chartSection e W := by
      rw [span]
      exact baseSpace_eq_chartSection e z hp
    have orth := coordinateAnnihilator_chart e W _ chart
    rw [← baseSpace_coordinateAnnihilator, coordinateAnnihilator_involutive] at orth
    exact ⟨dualChartCoordinates W, cover U hU _ _ orth, dualChartCoordinates_involutive W⟩

end DimensionGrowth
