/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowComparison
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import TauCeti.NumberTheory.Height.Finsupp
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Fixed integral tests for quadratic Chow forms. The same grid works
over the algebraic closure, and its number-field evaluation height is
bounded before choosing any of the conics or their equations. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

abbrev ConicTestGrid := (Fin 4 → Fin 3) × (Fin 4 → Fin 3)

variable {k : Type} [Field k]

def chowGridPoint (i : ConicTestGrid) : Vec k 6 :=
  pluckerSix (quadraticGridPoint i.1) (quadraticGridPoint i.2)

theorem chowGrid_detects [CharZero k] (G : Poly k 6) (hom : G.IsHomogeneous 2) (v w : Vec k 4)
    (nz : eval (pluckerSix v w) G ≠ 0) : ∃ i : ConicTestGrid, eval (chowGridPoint i) G ≠ 0 := by
  have select (a b : Vec k 4) (h : eval (pluckerSix a b) G ≠ 0) :
      ∃ u : Fin 4 → Fin 3, eval (pluckerSix a (quadraticGridPoint u)) G ≠ 0 := by
    let g := linearPullback (pluckerSlice a) G
    have val (z) : eval z g = eval (pluckerSix a z) G := eval_linearPullback _ _ _
    have ng : g ≠ 0 := fun eq ↦ h ((val b).symm.trans (eq ▸ map_zero _))
    obtain ⟨u,hu⟩ := boundedQuadraticValue g ng (homogeneous_linearPullback _ hom).totalDegree_le
    exact ⟨u,fun eq ↦ hu ((val (quadraticGridPoint u)).trans eq)⟩
  have swap (a b : Vec k 4) : eval (pluckerSix b a) G = eval (pluckerSix a b) G := by
    rw [pluckerSix_swap,← neg_one_smul k,hom.eval_smul]
    simp
  obtain ⟨j,hj⟩ := select v w nz
  obtain ⟨i,hi⟩ := select (quadraticGridPoint j) v (fun eq ↦ hj ((swap v _).symm.trans eq))
  exact ⟨⟨i,j⟩,fun eq ↦ hi ((swap (quadraticGridPoint j) _).symm.trans eq)⟩

/-- Proportional evaluations on the grid extend to all geometric test
pairs, including pairs spanning a line contained in the conic plane. -/
theorem chowGrid_proportional_iff [CharZero k] (G H : Poly k 6) (hg : G.IsHomogeneous 2)
    (hh : H.IsHomogeneous 2) (c : k) :
    (∀ i : ConicTestGrid, eval (chowGridPoint i) G = c * eval (chowGridPoint i) H) ↔
    ∀ v w : Vec k 4, eval (pluckerSix v w) G = c * eval (pluckerSix v w) H := by
  refine ⟨fun grid v w ↦ ?_,fun h i ↦ h _ _⟩
  by_contra neq
  have nonzero : eval (pluckerSix v w) (G-C c*H) ≠ 0 := by simpa only [map_sub,map_mul,eval_C,ne_eq,sub_eq_zero] using neq
  obtain ⟨i,hi⟩ := chowGrid_detects _ (hg.sub (hh.C_mul _)) v w nonzero
  exact hi (by rw [map_sub,map_mul,eval_C,grid,sub_self])

/-- Fixed linear functionals on polynomials of bounded degree cost a
uniform factor in the projective coefficient height. -/
theorem fixedPolynomialFunctionals_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    {ι : Type} [Fintype ι] (f : ι → Poly K n →ₗ[K] K) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G : Poly K n, G.totalDegree ≤ d →
      Height.mulHeight (fun i ↦ f i G) ≤ C * coeffHeight G := by
  classical
  let D : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le d).toFinset
  have : Nonempty D := ⟨⟨0,by simp [D]⟩⟩
  let A (j : ι × D) := f j.1 (monomial j.2.val 1)
  let c : ℝ := (Nat.card D : ℝ) ^ Height.totalWeight K * Height.mulHeight A
  refine ⟨max 1 c,le_max_left ..,fun G hd ↦ ?_⟩
  have support : G.support ⊆ D := by
    intro u hu
    simpa only [D,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype u (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hu).trans hd
  let x (u : D) := G.coeff u.val
  have height : Height.mulHeight x = coeffHeight G :=
    (Finsupp.mulHeight_eq_of_support_subset G.coeff D support).symm
  have expansion : G = ∑ j : D, x j • monomial j.val 1 := by
    simp only [x, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort D (fun j ↦ monomial j (G.coeff j))]
    exact G.as_sum.trans (Finset.sum_subset support fun j _ out ↦ by simp [notMem_support_iff.mp out])
  have value (i : ι) : f i G = ∑ j : D, A (i,j) * x j := by
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, A] using congrArg (f i) expansion
  rw [funext value,← height]
  exact (Height.mulHeight_linearMap_apply_le A x).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Height.mulHeight_pos _).le)

/-- The special case of a fixed list of evaluation points. -/
theorem fixedPolynomialTests_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    {ι : Type} [Fintype ι] (p : ι → Vec K n) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G : Poly K n, G.totalDegree ≤ d →
      Height.mulHeight (fun i ↦ eval (p i) G) ≤ C * coeffHeight G :=
  fixedPolynomialFunctionals_height (fun i ↦ (aeval (R := K) (p i)).toLinearMap) d

theorem chowGrid_height (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Ψ : Poly K 6, Ψ.IsHomogeneous 2 →
      Height.mulHeight (fun i : ConicTestGrid ↦ eval (chowGridPoint i) Ψ) ≤ C * coeffHeight Ψ := by
  obtain ⟨C,h,est⟩ := fixedPolynomialTests_height (chowGridPoint (k := K)) 2
  exact ⟨C,h,fun Ψ hom ↦ est Ψ hom.totalDegree_le⟩

end DimensionGrowth
