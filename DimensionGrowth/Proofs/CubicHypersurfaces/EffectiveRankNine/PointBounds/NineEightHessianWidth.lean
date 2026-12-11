/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.FullHessianWidthCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! A rank-eight Hessian minor pays for all eight widths left after
removing a largest linear variable on the nine-dimensional quotient. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem nineEffective_eightHessian_weightSplit {K : Type} [Field K]
    {G : Poly K 9} {w : Vec ℝ 9} (hom : G.IsHomogeneous 3)
    (eff : effective G=9) (weights : normalWeights G w)
    (high : ∃ x : Vec (Alg K) 9,8≤(hessian (geometric G) x).rank) :
    (∑ i,w i)≤4 ∨ ∃ p,G.degreeOf p=1 ∧ (∑ j∈Finset.univ.erase p,w j)≤4 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ordered : Monotone u := Tuple.monotone_sort w
  by_cases light : u 8≤1/2
  · left
    have cap (i : Fin 9) : u i≤1/2 := (ordered (Fin.le_last i)).trans light
    have triple : u 0+u 1+u 7≤1 := cubicPartial_weightTriple (m:=7) hom eff weights
    have sum : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8 := by
      rw [←Equiv.sum_comp σ w]
      simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
      rfl
    linarith [cap 2,cap 3,cap 4,cap 5,cap 6,cap 8]
  right
  let p := σ 8
  have largest (i : Fin 9) : w i≤w p :=
    (congrArg w (σ.apply_symm_apply i)).symm.trans_le (ordered (Fin.le_last (σ.symm i)))
  have dropped (f : Fin 8 ↪ Fin 9) : (∑ i,w i)≤(∑ i,w (f i))+w p := by
    obtain ⟨e,h⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin 8 → Fin 9) f
      (Fin.castSucc_injective 8) f.injective
    calc
      _ = ∑ i,w (e i) := (Equiv.sum_comp e w).symm
      _ = (∑ i,w (f i))+w (e (Fin.last 8)) := by rw [Fin.sum_univ_castSucc]; simp only [h]
      _ ≤ _ := add_le_add le_rfl (largest _)
  obtain ⟨x,rank⟩ := high
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ 8).mp rank
  have geom : normalWeights (geometric G) w := ⟨weights.1,fun i hi ↦ weights.2 i (by
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using hi)⟩
  have price := hessianMinor_weight (hom.map _) geom x (t:=0) (fun i _ ↦ (weights.1 i).1) a b minor
  norm_num at price
  refine ⟨p,le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge light)) (effective_degreeOf_pos eff _),?_⟩
  linarith [Finset.univ.sum_erase_add w (Finset.mem_univ p),dropped a,dropped b]

/-- The endpoint is included and the bound uses the height of the
original equation over the fixed number field. -/
theorem nineEffective_eightHessian_shortFree_atHeight (K : Type) [Field K] [NumberField K]
    (n : ℕ) (lo : 10≤n) (hi : n≤12) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ effective F=9 ∧
      (∃ x,8≤(hessian (geometric F) x).rank) ∧
      coeffHeight F≤B^(((n-9:ℕ):ℝ)/4) ∧ shortFree F (M*B)) := by
  have cap : ((n-9:ℕ):ℝ)≤3 := by exact_mod_cast (show n-9≤3 by omega)
  apply effectiveQuotient_shortFree_familyAtHeight boxesAndGrid_proved K n 8 (by decide) (by omega)
    (((n-9:ℕ):ℝ)/4) (by linarith) 4 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rintro F G w L ⟨x,rank⟩ _ values hom eff weights
  apply nineEffective_eightHessian_weightSplit hom eff weights
  let P := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have ground : F=linearPullback L G := MvPolynomial.funext fun v ↦ (values v).trans (eval_linearPullback L v G).symm
  have eq : geometric F=linearPullback P (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have geometricHom : (geometric G).IsHomogeneous 3 := hom.map _
  rw [eq,hessian_linearPullback P geometricHom] at rank
  exact ⟨P x,rank.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))⟩

end DimensionGrowth
