/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMonomialWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The weight estimate for a cubic with four essential variables in the count for cones over
cubic surfaces. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- For an essential cubic in at least two variables, the two lightest
weights plus the second heaviest sum to at most one. Otherwise the last
two partial derivatives are supported on a single square. -/
theorem cubicPartial_weightTriple {k : Type} [Field k] {m : ℕ} {G : Poly k (m+2)} {w : Vec ℝ (m+2)}
    (hom : G.IsHomogeneous 3) (rank : effective G = m+2) (weights : normalWeights G w) :
    let σ := Tuple.sort w
    w (σ 0) + w (σ ⟨1, by omega⟩) + w (σ (Fin.natAdd m (0 : Fin 2))) ≤ 1 := by
  classical
  let σ := Tuple.sort w
  have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
  let top (i : Fin 2) := σ (Fin.natAdd m i)
  let sq := Finsupp.single (σ 0) 2
  let second : Fin (m+2) := ⟨1, by omega⟩
  change w (σ 0) + w (σ second) + w (top 0) ≤ 1
  by_contra! large
  have lowest (j : Fin (m+2)) : w (σ 0) ≤ w j := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (sorted (Fin.zero_le (σ.symm j)))
  have next (j : Fin (m+2)) (h : j ≠ σ 0) : w (σ second) ≤ w j := by
    have nz : σ.symm j ≠ 0 := fun eq ↦ h ((σ.apply_symm_apply j).symm.trans (congrArg σ eq))
    have le : second ≤ σ.symm j := by
      change 1 ≤ (σ.symm j).val
      exact Nat.one_le_iff_ne_zero.mpr fun h ↦ nz (Fin.ext (by simpa using h))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using sorted le
  have onlySquare (i : Fin 2) (a : Fin (m+2) →₀ ℕ) (mem : a ∈ (pderiv (top i) G).support) : a = sq := by
    have deg : a.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hom.pderiv (mem_support_iff.mp mem)
    obtain ⟨j,b,ab,bd⟩ := split_degree_succ (d := 1) deg
    obtain ⟨l,c,bc,cd⟩ := split_degree_succ (d := 0) bd
    rw [(Finsupp.degree_eq_zero_iff c).mp cd, add_zero] at bc
    rw [bc] at ab
    have nonzero := mem_support_iff.mp mem
    rw [coeff_pderiv] at nonzero
    have term := weights.2 _ (mem_support_iff.mpr (left_ne_zero_of_mul nonzero))
    have unit (h : Fin (m+2)) : (∑ z, ((Finsupp.single h 1 : Fin (m+2) →₀ ℕ) z : ℝ)*w z) = w h := by
      simp [Finsupp.single_apply]
    rw [ab] at term
    simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, unit] at term
    have heavy : w (top 0) ≤ w (top i) := sorted (show Fin.natAdd m (0 : Fin 2) ≤ Fin.natAdd m i by
      change m+0 ≤ m+i.val
      omega)
    by_cases h : j = σ 0
    · by_cases h' : l = σ 0
      · rw [ab, h, h', ← Finsupp.single_add]
      · linarith [next l h', lowest j]
    · linarith [next j h, lowest l]
  let P (i : Fin 2) := pderiv (top i) G
  let W := Submodule.span k ({monomial sq (1:k)} : Set (Poly k (m+2)))
  have subset : Submodule.span k (Set.range P) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq := eq_monomial_of_support_subset_singleton (onlySquare i)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(P i).coeff sq, ?_⟩
    simpa [smul_monomial] using eq.symm
  have independent : LinearIndependent k (fun i ↦ pderiv i G) :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by simpa only [Fintype.card_fin, Set.finrank, effective] using rank.symm)
  have pair : LinearIndependent k P := independent.comp top (σ.injective.comp (Fin.natAdd_injective 2 m))
  have dim := (Submodule.finrank_mono subset).trans (finrank_span_le_card ({monomial sq (1:k)} : Set (Poly k (m+2))))
  rw [finrank_span_eq_card pair] at dim
  simp at dim

/-- The four weights have sum at most two. -/
theorem quaternaryCubic_weightSum {k : Type} [Field k] {G : Poly k 4} {w : Vec ℝ 4}
    (hom : G.IsHomogeneous 3) (rank : effective G = 4) (weights : normalWeights G w) :
    ∑ i, w i ≤ 2 := by
  classical
  let σ := Tuple.sort w
  have three : w (σ 0) + w (σ 1) + w (σ 2) ≤ 1 := cubicPartial_weightTriple (m := 2) hom rank weights
  rw [← Equiv.sum_comp σ w, Fin.sum_univ_four]
  linarith [(weights.1 (σ 3)).2]

/-- In the coordinates supplied by `Claim.quotientMonomials` the actual kernel has
Plücker height at most A³ H(F)², uniformly in the equation. -/
theorem quaternaryQuotient_vertexHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {A : ℝ} {G : Poly K 4} {w : Vec ℝ 4} (unit : 1 ≤ A)
    (hom : F.IsHomogeneous 3) (rank : effective F = 4) (frame : quotientFrame F A G w) :
    ∃ L : Vec K n →ₗ[K] Vec K 4, Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧
      planeHeight (LinearMap.ker L) ≤ A^3*(coeffHeight F)^2 := by
  obtain ⟨L, onto, values, weights, height, _⟩ := frame
  obtain ⟨s, sectionEq⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have equation : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have sectionForm : linearPullback s F = G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback, values, show L (s x) = x from DFunLike.congr_fun sectionEq x]
  have quotientRank : effective G = 4 := (effective_le_variables G).antisymm
    (rank.symm.le.trans ((congrArg effective equation).le.trans (effective_pullback_le_effective L G)))
  have sum := quaternaryCubic_weightSum (sectionForm ▸ homogeneous_linearPullback s hom) quotientRank weights
  have base : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le unit (Height.one_le_mulHeight _)
  refine ⟨L, onto, values, height.trans ?_⟩
  calc
    _ ≤ A*(A*coeffHeight F)^(2:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le base sum) (zero_le_one.trans unit)
    _ = A^3*(coeffHeight F)^2 := by norm_num; ring

end DimensionGrowth
