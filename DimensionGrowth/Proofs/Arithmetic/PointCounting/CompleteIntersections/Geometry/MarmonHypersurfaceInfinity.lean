/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHypersurfaceCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.IrreducibleLinearSection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-! Irreducibility from the Jacobian locus at infinity and the affine
Marmon error in the Lang–Weil range. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Marmon

/-- Two nonconstant homogeneous factors meet in codimension at most
two. At every common zero the gradient of their product vanishes. -/
theorem hypersurface_irreducible_of_singularDimension {k : Type} [Field k] [IsAlgClosed k]
    {n d : ℕ} (F : Poly k (n+3)) (hom : F.IsHomogeneous d) (hd : 0 < d)
    (small : dimAtMost (singularCI (fun _ : Fin 1 ↦ F)) n) : Irreducible F := by
  have nz : F ≠ 0 := by
    rintro rfl
    have univ : singularCI (fun _ : Fin 1 ↦ (0 : Poly k (n+3))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      have jac : jacobian (fun _ : Fin 1 ↦ (0 : Poly k (n+3))) x = 0 := by
        ext i j
        simp [jacobian]
      exact ⟨fun _ ↦ map_zero _,by rw [jac, Matrix.rank_zero]; decide⟩
    have cap := affineDim_le_of_dimAtMost small
    rw [univ, affineDim_univ] at cap
    exact (by omega : ¬ n+3 ≤ n) (by exact_mod_cast cap)
  refine ⟨fun u ↦ hd.ne' ((hom.totalDegree nz).symm.trans ((isUnit_iff_totalDegree_eq_zero nz).mp u)), ?_⟩
  intro A B fac
  by_contra! both
  have prod : A*B ≠ 0 := fac ▸ nz
  rw [fac] at hom
  have za := (hom.of_mul_left (right_ne_zero_of_mul prod)).constantCoeff_eq_zero
    (mt (isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul prod)).mpr both.1)
  have zb := (hom.of_mul_right (left_ne_zero_of_mul prod)).constantCoeff_eq_zero
    (mt (isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul prod)).mpr both.2)
  let U := {x : Vec k (n+3) | ∀ P ∈ [A,B], eval x P = 0}
  have low : ((n+3 : ℕ) : WithBot ℕ∞) ≤ affineDim U + 2 :=
    equations_lower [A,B] (by simpa [MvPolynomial.eval_zero] using And.intro za zb)
  have inc : U ⊆ singularCI (fun _ : Fin 1 ↦ F) := by
    intro x hx
    have a := hx A (by simp)
    have b := hx B (by simp)
    have jac : jacobian (fun _ : Fin 1 ↦ F) x = 0 := by
      ext i j
      simp [jacobian, fac, a, b]
    exact ⟨fun _ ↦ by simp [fac,a],by rw [jac,Matrix.rank_zero]; decide⟩
  have up := (affineDim_mono inc).trans (affineDim_le_of_dimAtMost small)
  have cap := low.trans (add_le_add_left up 2)
  exact (by omega : ¬ n+3 ≤ n+2) (by exact_mod_cast cap)

/-- If the form at infinity is absolutely irreducible, homogenization
and the full-degree affine chart give absolute irreducibility of F. -/
theorem geometricIrreducible_of_atInfinity {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (positive : 0 < F.totalDegree) (leading : Irreducible (atInfinity F)) :
    Irreducible (geometric F) := by
  let G := geometric F
  let H := homogenized G G.totalDegree
  let J : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) (n+1) :=
    LinearMap.pi (Fin.cons 0 (fun i ↦ LinearMap.proj i))
  have zeroHead (x) : J x = Fin.cons 0 x := by
    funext i
    cases i using Fin.cases <;> simp [J]
  have top : homogeneousComponent G.totalDegree G = atInfinity F := by
    exact congrFun (leadingForms_map (fun _ : Fin 1 ↦ F)).symm 0
  have restriction : linearPullback J H = atInfinity F := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,zeroHead,←top]
    exact homogenized_atZero _ _ _
  have chart : firstChart 1 H = G := MvPolynomial.funext fun x ↦ (firstChart_eval ..).trans (homogenized_atOne G le_rfl x)
  have deg : G.totalDegree = F.totalDegree := by
    simp only [G,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have hom := homogenized_homogeneous G G.totalDegree
  change Irreducible G
  rw [←chart]
  exact firstChart_irreducible hom (irreducible_of_full_degree_section J hom (restriction ▸ leading))
    (deg ▸ positive) (congrArg totalDegree chart)

/-- For one equation the weak Lang–Weil error proves the complete
Marmon estimate as soon as the requested exponent is at least
the dimension minus one half. All counts use the original finite field. -/
theorem affineHypersurface_largeSingularBound (n b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (fs : Fin 1 → Poly k (n+3)) (s : ℤ),
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n+2) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → (n : ℤ) ≤ s+1 →
      |((locus fs).ncard : ℝ) - residueSize k^(n+2)| ≤
        C * residueSize k^(((n:ℝ)+4+s)/2) := by
  classical
  obtain ⟨A,hA,coarse⟩ := estimate_of_large_singular_bound (n+3) 1 b (by omega)
  let D := {j : Fin (b+1) // 2 ≤ j.val}
  choose c hc counts using fun d : D ↦ integralAffineHypersurface_count (n+1) (d.val.val) d.property
  let C := A + ∑ d : D, c d
  have hS : 0 ≤ ∑ d : D, c d := Finset.sum_nonneg (fun d _ ↦ hc d)
  have hC : 0 ≤ C := add_nonneg hA hS
  refine ⟨C,hC,?_⟩
  intro k _ _ fs s deg dim small lower
  let q := residueSize k
  have qpos : 0 < q := by change 0 < (Fintype.card k : ℝ); exact_mod_cast Fintype.card_pos (α := k)
  have nonneg := qpos.le
  by_cases large : (n:ℤ) ≤ s
  · have h := coarse k fs s (fun i ↦ (deg i).2) dim (by omega)
    have ex : (((n+3 : ℕ) : ℝ) - (1:ℕ) + 2 + s)/2 = ((n:ℝ)+4+s)/2 := by push_cast; ring
    rw [ex] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.rpow_nonneg nonneg _))
  · have hs : s+1 = (n:ℤ) := by omega
    rw [hs] at small
    let F := fs 0
    have uniform : fs = fun _ ↦ F := funext fun i ↦ congrArg fs (Subsingleton.elim i 0)
    have locusF : locus fs = {x | eval x F = 0} := by rw [uniform]; ext x; simp [locus]
    by_cases lin : F.totalDegree = 1
    · have all : ∀ i, (fs i).totalDegree = 1 := uniform ▸ fun _ ↦ lin
      have eq := linearCompleteIntersection_count (n := n+3) (r := 1) (by omega) fs all dim
      rw [eq]
      simp only [show n+3-1 = n+2 by omega, Nat.cast_pow, residueSize, sub_self, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · let d : D := ⟨⟨F.totalDegree, Nat.lt_succ_of_le (deg 0).2⟩,by have := (deg 0).1; change 2 ≤ (fs 0).totalDegree; dsimp only [F] at lin; omega⟩
      have leading : Irreducible (atInfinity F) := hypersurface_irreducible_of_singularDimension
        (atInfinity F) ((homogeneousComponent_mem ..).map _) (deg 0).1 (by simpa only [uniform] using small)
      have absolute := geometricIrreducible_of_atInfinity F (deg 0).1 leading
      have h := counts d k F rfl absolute
      have cC : c d ≤ C := (Finset.single_le_sum (f := c) (fun j _ ↦ hc j) (Finset.mem_univ d)).trans
        (le_add_of_nonneg_left hA)
      have hsR : (s:ℝ)+1 = n := by exact_mod_cast hs
      have scale : q^(n+1)*√q = q^(((n:ℝ)+4+s)/2) := by
        rw [Real.sqrt_eq_rpow, ←Real.rpow_natCast, ←Real.rpow_add qpos]
        congr 1
        push_cast
        linarith
      rw [locusF]
      exact h.trans <| by rw [mul_assoc,scale]; exact mul_le_mul_of_nonneg_right cC (Real.rpow_nonneg nonneg _)

/-- The original affine complete-intersection estimate for all systems
in at most three variables, at every allowed singularity bound. -/
theorem affineCompleteIntersection_lowAmbient (n r b : ℕ) (room : r < n) (ambient : n ≤ 3) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly k n) (s : ℤ),
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤
        C * residueSize k^(((n:ℝ)-r+2+s)/2) := by
  by_cases none : r = 0
  · subst r
    refine ⟨0,?_⟩
    intro k _ _ fs s _ dim _ _
    rw [linearCompleteIntersection_count room.le fs (fun i ↦ Fin.elim0 i) dim]
    simp [residueSize]
  by_cases special : n = 3 ∧ r = 1
  · obtain ⟨rfl,rfl⟩ := special
    obtain ⟨C,_,bound⟩ := affineHypersurface_largeSingularBound 0 b
    refine ⟨C,?_⟩
    intro k _ _ fs s deg dim smooth hs
    simpa only [Nat.cast_zero, zero_add, Nat.cast_ofNat, Nat.cast_one, show (3:ℝ)-1+2 = 4 by norm_num]
      using bound k fs s deg dim smooth (by omega)
  · obtain ⟨C,_,bound⟩ := estimate_of_large_singular_bound n r b room
    refine ⟨C,?_⟩
    intro k _ _ fs s deg dim _ hs
    exact bound k fs s (fun i ↦ (deg i).2) dim (by omega)

end DimensionGrowth.Marmon
