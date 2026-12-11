/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFanoCharts
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PlanePluckerCoordinates
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PluckerCoordinates
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The scalar cone of the actual Plücker image on each pivot chart.
All 6³ ordered maximal minors are used, as in the definition of the
relative Plücker height. Repeated columns give zero coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

def planePluckerVector (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) : Vec k 216 :=
  planeChartPlucker e W ∘ (finFunctionFinEquiv : (Fin 3 → Fin 6) ≃ Fin 216).symm

def planePivot (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) : Fin 216 := finFunctionFinEquiv (e ∘ Sum.inl)

theorem planePlucker_pivot (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) :
    planeChartPlucker e W (e ∘ Sum.inl) = 1 := by
  change Matrix.det _ = 1
  rw [← Matrix.det_one (n := Fin 3) (R := k)]
  apply congrArg Matrix.det
  ext i j
  simp [Function.comp_def]

theorem planePluckerVector_pivot (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) :
    planePluckerVector e W (planePivot e) = 1 := by
  simp [planePluckerVector, planePivot, planePlucker_pivot]

theorem planePlucker_entryIndices (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) :
    ∃ a : Fin 9 → Fin 216, ∀ W : Vec k 9, planePluckerVector e W ∘ a = W := by
  choose col hc using planePlucker_entry (k := k) e
  let pair := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm
  let a (l : Fin 9) := finFunctionFinEquiv (col (pair l).1 (pair l).2)
  refine ⟨a, fun W ↦ funext fun l ↦ ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).surjective l
  simpa only [a, pair, planePluckerVector, Function.comp_apply, Equiv.symm_apply_apply,
    entryMatrix, Matrix.of_apply] using hc i j W

theorem planePluckerVector_ne_zero (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) :
    planePluckerVector e W ≠ 0 := by
  intro eq
  have h := congrFun eq (finFunctionFinEquiv (e ∘ Sum.inl))
  simp only [planePluckerVector, Function.comp_apply, Equiv.symm_apply_apply, planePlucker_pivot,
    Pi.zero_apply, one_ne_zero] at h

def planePluckerPoint (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) : Point k 216 :=
  Projectivization.mk k _ (planePluckerVector_ne_zero e W)

theorem planePluckerPoint_injective (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) :
    Function.Injective (planePluckerPoint (k := k) e) := by
  intro W V eq
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp eq
  have pivot := congrFun hs (finFunctionFinEquiv (e ∘ Sum.inl))
  have one : s = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, planePluckerVector, Function.comp_apply,
      Equiv.symm_apply_apply, planePlucker_pivot, mul_one] using pivot
  rw [one, one_smul] at hs
  apply planeChartPlucker_injective e
  exact funext fun j ↦ by
    simpa only [planePluckerVector, Function.comp_apply, Equiv.symm_apply_apply] using
      (congrFun hs (finFunctionFinEquiv j)).symm

theorem planePluckerPoint_height (K : Type) [Field K] [NumberField K] (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec K 9) :
    (planePluckerPoint e W).mulHeight = planeHeight (LinearMap.range (chartSectionMap e W)) := by
  let J := chartSectionMap e W
  let E := LinearEquiv.ofInjective J (chartSectionMap_injective e W)
  let b := (Pi.basisFun K (Fin 3)).map E
  have row (i : Fin 3) (j : Fin 6) : (b i : Vec K 6) j =
      Sum.elim ((1 : Matrix (Fin 3) (Fin 3) K) i) ((entryMatrix W) i) (e.symm j) := by
    change J (Pi.basisFun K (Fin 3) i) j = _
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp [J, chartSectionMap, chartVector, Pi.basisFun_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm]
  rw [planePluckerPoint, Projectivization.mulHeight_mk, planePluckerVector, Height.mulHeight_comp_equiv,
    planeHeight_eq_basisMinors _ b]
  apply congrArg Height.mulHeight
  funext c
  apply congrArg Matrix.det
  ext i j
  exact (row i (c j)).symm

def planePluckerCone (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec k 9)) : Set (Vec k 216) :=
  {z | ∃ W ∈ S, ∃ a : k, a • planePluckerVector e W = z}

private def scaledMinor (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (j : Fin 216) : Poly k (9+1) :=
  let c : Fin 3 → Fin 6 := finFunctionFinEquiv.symm j
  let frame : Matrix (Fin 3) (Fin 6) (Poly k (9+1)) := Matrix.of fun i h ↦
    Sum.elim (fun l ↦ C ((1 : Matrix (Fin 3) (Fin 3) k) i l))
      (fun l ↦ X ((finProdFinEquiv (i,l)).castAdd 1)) (e.symm h)
  X ((0 : Fin 1).natAdd 9) * (frame.submatrix id c).det

private theorem scaledMinor_value (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) (a : Vec k 1) (j : Fin 216) :
    eval (Fin.append W a) (scaledMinor e j) = a 0 * planePluckerVector e W j := by
  rw [scaledMinor, map_mul, eval_X, Fin.append_right, RingHom.map_det]
  congr 1
  apply congrArg Matrix.det
  ext i l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  cases e.symm (finFunctionFinEquiv.symm j l) with
  | inl h => simp
  | inr h => simp [entryMatrix]

private theorem scaledMinor_degree (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (j : Fin 216) :
    (scaledMinor (k := k) e j).totalDegree ≤ 4 := by
  unfold scaledMinor
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  apply Nat.add_le_add_left (show _ ≤ 3 from ?_) 1
  apply (totalDegree_det_le (d := 1) ?_).trans (by simp)
  intro i l
  dsimp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  cases e.symm (finFunctionFinEquiv.symm j l) <;> simp

/-- Polynomial equations for the normalized ordered minors in the nine
entries of the chart. -/
theorem planePluckerVector_polynomial (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) :
    ∃ m : Fin 216 → Poly k 9, ∀ (W : Vec k 9) j, eval W (m j) = planePluckerVector e W j := by
  let v : Fin (9+1) → Poly k 9 := Fin.append (fun i ↦ X i) (fun _ ↦ 1)
  refine ⟨fun j ↦ aeval v (scaledMinor (k := k) e j), fun W j ↦ ?_⟩
  change aeval (R := k) W (aeval v (scaledMinor e j)) = _
  rw [comp_aeval_apply]
  have coords : (fun i ↦ aeval W (v i)) = Fin.append W (fun _ : Fin 1 ↦ 1) := by
    funext i
    cases i using Fin.addCases <;> simp [v, -Fin.natAdd_eq_addNat]
  rw [coords, MvPolynomial.aeval_eq_eval, scaledMinor_value, one_mul]

/-- Passing from an affine chart to homogeneous coordinates increases
the dimension bound by at most one and preserves uniform bounded
complexity of the actual constructible image. -/
theorem planePluckerCone_geometry (b : ℕ) : ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec k 9)), complexity S b → dimAtMost S 2 →
      complexity (planePluckerCone e S) B ∧ dimAtMost (planePluckerCone e S) 3 := by
  obtain ⟨B, bound⟩ := parametrizedImage_complexity 9 1 216 b 4
  refine ⟨B, ?_⟩
  intro k _ _ e S cb db
  have eq : planePluckerCone e S = parametrizedImage S (scaledMinor e) := by
    ext z
    constructor
    · rintro ⟨W, hw, a, rfl⟩
      exact ⟨W, hw, fun _ ↦ a, funext fun j ↦ scaledMinor_value e W _ j⟩
    · rintro ⟨W, hw, t, rfl⟩
      exact ⟨W, hw, t 0, funext fun j ↦ (scaledMinor_value e W t j).symm⟩
  rw [eq]
  refine ⟨bound k S _ cb (scaledMinor_degree e), dimAtMost_of_affineDim_le _ ?_⟩
  exact (parametrizedImage_dimension S (scaledMinor e)).trans
    (add_le_add (affineDim_le_of_dimAtMost db) (le_refl (1 : WithBot ℕ∞)))

end DimensionGrowth
