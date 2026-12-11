/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.EffectiveQuotientWidthCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBaseWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! A geometric point of Hessian rank eight improves the coefficient-height
range for eight-variable effective quotients in the original arithmetic box. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- If a weight exceeds one half, its coordinate is linear and deleting it
leaves weight at most seven halves by the full Hessian minor. When all
weights are at most one half, the cubic partials save another half. -/
theorem eightEffective_fullHessian_weightSplit {K : Type} [Field K]
    {G : Poly K 8} {w : Vec ℝ 8} (hom : G.IsHomogeneous 3)
    (eff : effective G = 8) (weights : normalWeights G w)
    (full : ∃ x : Vec (Alg K) 8, 8 ≤ (hessian (geometric G) x).rank) :
    (∑ i,w i) ≤ 7/2 ∨ ∃ p, G.degreeOf p = 1 ∧ (∑ j ∈ Finset.univ.erase p,w j) ≤ 7/2 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  by_cases light : u 7 ≤ 1/2
  · left
    have ordered : Monotone u := Tuple.monotone_sort w
    have cap (i : Fin 8) : u i ≤ 1/2 := (ordered (Fin.le_last i)).trans light
    have triple : u 0+u 1+u 6 ≤ 1 := cubicPartial_weightTriple (m:=6) hom eff weights
    have sum : ∑ i,w i = u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
      rw [← Equiv.sum_comp σ w]
      simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
      rfl
    linarith [cap 2,cap 3,cap 4,cap 5,cap 7]
  · right
    obtain ⟨x,hx⟩ := full
    obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (hessian (geometric G) x) 8).mp hx
    have geometricWeights : normalWeights (geometric G) w := by
      refine ⟨weights.1,fun i hi ↦ weights.2 i ?_⟩
      simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using hi
    have price := hessianMinor_weight (hom.map (algebraMap K (Alg K))) geometricWeights x
      (t:=0) (fun i _ ↦ (weights.1 i).1) a b minor
    have perm (f : Fin 8 ↪ Fin 8) : (∑ i,w (f i)) = ∑ i,w i :=
      Equiv.sum_comp (Equiv.ofBijective f ((Finite.injective_iff_bijective).mp f.injective)) w
    rw [perm a,perm b,mul_zero,zero_add] at price
    norm_num at price
    have heavy : 1/2 < w (σ 7) := lt_of_not_ge light
    refine ⟨σ 7,le_antisymm (heavyWeight_degreeOf_le_one weights heavy) (effective_degreeOf_pos eff _),?_⟩
    linarith [Finset.univ.sum_erase_add w (Finset.mem_univ (σ 7))]

/-- In ten or eleven original coordinates a geometric Hessian of rank eight
pays for the eight-variable quotient up to height `B^((n−8)/(7/2))`. -/
theorem eightEffective_fullHessian_shortFree_atHeight (K : Type) [Field K] [NumberField K]
    (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 11) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧
      (∃ x : Vec (Alg K) n, 8 ≤ (hessian (geometric F) x).rank) ∧
      coeffHeight F ≤ B^(((n-8:ℕ):ℝ)/(7/2)) ∧ shortFree F (M*B)) := by
  have cap : ((n-8:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show n-8 ≤ 3 by omega)
  apply effectiveQuotient_shortFree_familyAtHeight boxesAndGrid_proved K n 7 (by decide) (by omega)
    (((n-8:ℕ):ℝ)/(7/2)) (by linarith) (7/2) (7/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rintro F G w L ⟨x,rank⟩ _ values hom eff weights
  apply eightEffective_fullHessian_weightSplit hom eff weights
  let P := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have ground : F = linearPullback L G := MvPolynomial.funext fun v ↦
    (values v).trans (eval_linearPullback L v G).symm
  have eq : geometric F = linearPullback P (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have geometricHom : (geometric G).IsHomogeneous 3 := hom.map _
  rw [eq,hessian_linearPullback P geometricHom] at rank
  exact ⟨P x,rank.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))⟩

end DimensionGrowth
