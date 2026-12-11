/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSingularLocus
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.Algebra.Polynomials.HomogeneousProportionalityDimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The two geometric hypotheses in Marmon's affine point count after
homogenization (Acta Arith. 141, Proposition 3.2). All dimension and
Jacobian tests are carried out over the algebraic closure. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Marmon

variable {k : Type} [Field k] {n r : ℕ}

def locus (fs : Fin r → Poly k n) : Set (Vec k n) := {x | ∀ i, eval x (fs i) = 0}

def closureForms (fs : Fin r → Poly k n) (i : Fin r) : Poly k (n+1) :=
  homogenized (fs i) (fs i).totalDegree

def leadingForms (fs : Fin r → Poly k n) (i : Fin r) : Poly k n :=
  homogeneousComponent (fs i).totalDegree (fs i)

theorem closureForms_one (fs : Fin r → Poly k n) (x : Vec k n) :
    Fin.cons 1 x ∈ locus (closureForms fs) ↔ x ∈ locus fs := by
  simp only [locus, Set.mem_ofPred_eq, closureForms, homogenized_atOne _ le_rfl]

theorem closureForms_zero (fs : Fin r → Poly k n) (x : Vec k n) :
    Fin.cons 0 x ∈ locus (closureForms fs) ↔ x ∈ locus (leadingForms fs) := by
  simp only [locus, Set.mem_ofPred_eq, closureForms, leadingForms, homogenized_atZero]

theorem closureForms_map (fs : Fin r → Poly k n) :
    (fun i ↦ geometric (closureForms fs i)) = closureForms (fun i ↦ geometric (fs i)) := by
  funext i
  simp only [geometric, closureForms, homogenized_map, totalDegree,
    support_map_of_injective _ (algebraMap k (Alg k)).injective]

theorem leadingForms_map (fs : Fin r → Poly k n) :
    (fun i ↦ atInfinity (fs i)) = leadingForms (fun i ↦ geometric (fs i)) := by
  funext i
  simp only [atInfinity, geometric, leadingForms, boundary_map_homogeneousComponent,
    totalDegree, support_map_of_injective _ (algebraMap k (Alg k)).injective]

private theorem locus_eq_zeroLocus (fs : Fin r → Poly k n) :
    locus fs = zeroLocus k (Ideal.span (Set.range fs)) := by
  ext x
  simp [locus, zeroLocus_span, aeval_eq_eval]

section Geometry
variable [IsAlgClosed k] (fs : Fin r → Poly k n)

theorem closure_dimension {d : ℕ} (hd : dimAtMost (locus (leadingForms fs)) d) :
    dimAtMost (locus (closureForms fs)) (d+1 : ℕ) := by
  rw [locus_eq_zeroLocus]
  refine homogeneousCone_dimension_of_firstCut _ ?_ _ hd ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, homogenized_homogeneous ..⟩
  · intro z hz head
    apply (closureForms_zero fs _).mp
    change Fin.cons 0 (Fin.tail z) ∈ locus (closureForms fs)
    rw [← head, Fin.cons_self_tail, locus_eq_zeroLocus]
    exact hz

theorem closure_expected_dimension (hr : r < n) (positive : ∀ i, 1 ≤ (fs i).totalDegree)
    (hd : affineDim (locus (leadingForms fs)) = ↑(n-r)) :
    affineDim (locus (closureForms fs)) = ↑(n+1-r) := by
  have upper := affineDim_le_of_dimAtMost (closure_dimension fs (dimAtMost_of_affineDim_le _ hd.le))
  have van (i : Fin r) : eval 0 (closureForms fs i) = 0 := by
    rw [eval_zero]
    exact (homogenized_homogeneous (fs i) (fs i).totalDegree).coeff_eq_zero (by
      simpa using (Nat.ne_of_lt (positive i)))
  have lower := equations_lower (List.ofFn (closureForms fs)) (by simpa using van)
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    List.length_ofFn] at lower
  change (↑(n+1) : WithBot ℕ∞) ≤ affineDim (locus (closureForms fs)) + ↑r at lower
  obtain empty | ⟨a, eq, cap⟩ := closure_dimension fs (dimAtMost_of_affineDim_le _ hd.le)
  · rw [empty, affineDim, vanishingIdeal_empty, ringKrullDim_eq_bot_of_subsingleton] at lower
    simp at lower
  · rw [eq] at lower upper ⊢
    have lo : n+1 ≤ a+r := by exact_mod_cast lower
    have hi : a ≤ n-r+1 := by exact_mod_cast upper
    exact_mod_cast (show a = n+1-r by omega)

theorem affine_dimension {d : ℕ} (hd : dimAtMost (locus (leadingForms fs)) d) :
    dimAtMost (locus fs) d := by
  have closed := closure_dimension fs hd
  have stable (t : k) (_ : t ≠ 0) (z : Vec k (n+1)) (hz : z ∈ locus (closureForms fs)) :
      t • z ∈ locus (closureForms fs) := fun i ↦ by
    exact ((homogenized_homogeneous (fs i) _).eval_smul t z).trans (by rw [← closureForms, hz i, mul_zero])
  have chart := scalarStable_nonzeroLevel_dimension closed stable (X (0 : Fin (n+1))) (1 : k) (by simp)
  apply dimAtMost_subset _ (coordinateImage_dimAtMost chart Fin.succ)
  intro x hx
  exact ⟨Fin.cons 1 x, ⟨(closureForms_one fs x).mpr hx, by simp⟩, rfl⟩

/-- Restricting the Jacobian to the hyperplane deletes its normal column. -/
theorem closure_singular_dimension {d : ℕ} (positive : ∀ i, 1 ≤ (fs i).totalDegree)
    (hd : dimAtMost (singularCI (leadingForms fs)) d) :
    dimAtMost (singularCI (closureForms fs)) (d+1 : ℕ) := by
  have top (i) : firstChart 0 (closureForms fs i) = leadingForms fs i := by
    apply MvPolynomial.funext
    intro x
    exact (firstChart_eval ..).trans (homogenized_atZero ..)
  have hom (i) : (closureForms fs i).IsHomogeneous ((fs i).totalDegree-1+1) := by
    rw [Nat.sub_add_cancel (positive i)]
    exact homogenized_homogeneous ..
  apply Katz.singularCI_dimension_of_cut hom (X (0 : Fin (n+1))) (by simp)
  apply dimAtMost_of_affineDim_le
  let L : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.funLeft _ _ Fin.succ
  let J : Vec k n →ₗ[k] Vec k (n+1) := LinearMap.pi (Fin.cons 0 fun i ↦ LinearMap.proj i)
  apply (linearImage_dimension_le _ _ L J ?_ ?_).trans (affineDim_le_of_dimAtMost hd)
  · rintro z ⟨⟨van, bad⟩, head⟩
    have head' : z 0 = 0 := by simpa using head
    have reconstruct : Fin.cons (0 : k) (L z) = z := by rw [← head']; exact Fin.cons_self_tail z
    refine ⟨(closureForms_zero fs _).mp (reconstruct.symm ▸ van), ?_⟩
    have jac : jacobian (leadingForms fs) (L z) = (jacobian (closureForms fs) z).submatrix id Fin.succ := by
      ext i j
      change eval (L z) (pderiv j (leadingForms fs i)) = eval z (pderiv j.succ (closureForms fs i))
      have restrict : pderiv j (firstChart 0 (closureForms fs i)) =
          firstChart 0 (pderiv j.succ (closureForms fs i)) := by
        rw [firstChart, pderiv_aeval, Fin.sum_univ_succ]
        simp [pderiv_X, Pi.single_apply]
      rw [← top, restrict]
      exact (firstChart_eval ..).trans (congrArg (fun y ↦ eval y _) reconstruct)
    rw [jac]
    exact (Matrix.rank_submatrix_le _ id Fin.succ).trans_lt bad
  · rintro z ⟨_, head⟩
    funext i
    cases i using Fin.cases with
    | zero => exact (by simpa using head : z 0 = 0).symm
    | succ i => rfl

end Geometry

/-- Uniform upper bound for a system of bounded degree over the original
finite field, with the dimension measured over its algebraic closure. -/
theorem equationCount (n r b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly k n) (s : ℕ),
      (∀ i, (fs i).totalDegree ≤ b) → dimAtMost (locus (fun i ↦ geometric (fs i))) s →
      ((locus fs).ncard : ℝ) ≤ C * residueSize k^s := by
  obtain ⟨c, count⟩ := finiteFieldConstructible_count (n + max r b + 1) n
  refine ⟨max 0 c, le_max_left .., ?_⟩
  intro k _ _ fs s deg hd
  let gs := fun i ↦ geometric (fs i)
  let U : Chart (Alg k) n := ⟨List.ofFn gs, []⟩
  have cx : U.bounded (max r b) := by
    refine ⟨by simp [U], ?_⟩
    simp only [U, List.append_nil, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i
    simpa only [gs, geometric, totalDegree, support_map_of_injective _ (algebraMap k (Alg k)).injective]
      using (deg i).trans (le_max_right r b)
  have eq : U.carrier = locus gs := by ext x; simp [U, Chart.carrier, locus]
  have estimate := (count k U.carrier s (Chart.complexity_carrier cx) (eq ▸ hd)).2
  have rational : {x : Vec k n | geomGrid U.carrier x} = locus fs := by
    ext x
    let ι := algebraMap k (Alg k)
    have ev (g : Poly k n) : eval (extendVec ι x) (geometric g) = ι (eval x g) :=
      (MvPolynomial.map_eval ι x g).symm
    change (extendVec ι x ∈ U.carrier) ↔ _
    rw [eq]
    simp only [locus, Set.mem_ofPred_eq, gs, ev, map_eq_zero]
  rw [rational] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _))

/-- In the range where the required error exponent is at least the affine
dimension, a uniform geometric grid count proves the full two-sided bound. -/
theorem estimate_of_large_singular_bound (n r b : ℕ) (hr : r < n) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly k n) (s : ℤ),
      (∀ i, (fs i).totalDegree ≤ b) → affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      (n : ℤ)-r ≤ s+2 →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤ C * residueSize k^(((n : ℝ)-r+2+s)/2) := by
  obtain ⟨c, hc, count⟩ := equationCount n r b
  refine ⟨c+1, by positivity, ?_⟩
  intro k _ _ fs s deg hd coarse
  rw [leadingForms_map] at hd
  have estimate := count k fs (n-r : ℕ) deg (affine_dimension _ (dimAtMost_of_affineDim_le _ hd.le))
  have q : 1 ≤ residueSize k := by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have larger : residueSize k^(n-r) ≤ residueSize k^(((n : ℝ)-r+2+s)/2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hr.le]
    apply Real.rpow_le_rpow_of_exponent_le q
    have : (n : ℝ)-r ≤ s+2 := by exact_mod_cast coarse
    linarith
  calc
    _ ≤ ((locus fs).ncard : ℝ) + residueSize k^(n-r) := by
      simpa only [abs_of_nonneg (Nat.cast_nonneg (locus fs).ncard (α := ℝ)),
        abs_of_nonneg (pow_nonneg (zero_le_one.trans q) _)]
        using abs_sub ((locus fs).ncard : ℝ) (residueSize k^(n-r))
    _ ≤ (c+1) * residueSize k^(n-r) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left larger (by positivity)

end DimensionGrowth.Marmon
