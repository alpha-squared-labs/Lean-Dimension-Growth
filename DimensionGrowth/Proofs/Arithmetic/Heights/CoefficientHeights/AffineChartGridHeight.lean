/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A fixed integer grid in the affine chart with last coordinate one
recovers the relative coefficient height of a homogeneous form. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

def affineChartGridPoint (k : Type) [Semiring k] {n d : ℕ} (u : Fin n → Fin (d+1)) : Vec k (n+1) :=
  Fin.snoc (fun i ↦ ((u i).val : k)) 1

theorem affineChartGrid_detects {k : Type} [Field k] [CharZero k] {n d : ℕ}
    (P : Poly k (n+1)) (hom : P.IsHomogeneous d)
    (zero : ∀ u : Fin n → Fin (d+1), eval (affineChartGridPoint k u) P = 0) : P = 0 := by
  let sub : Fin (n+1) → Poly k n := Fin.snoc (X : Fin n → Poly k n) (C 1)
  let Q := aeval sub P
  have val (x : Vec k n) : eval x Q = eval (Fin.snoc x 1) P := by
    change aeval (R := k) x (aeval sub P) = _
    rw [comp_aeval_apply]
    have same : (fun i ↦ aeval x (sub i)) = Fin.snoc x 1 := by
      funext i
      cases i using Fin.lastCases <;> simp [sub]
    rw [same]
    rfl
  have deg : Q.totalDegree ≤ d := by
    have le := totalDegree_aeval_le (D := 1) P (f := sub) (fun i _ ↦ by
      cases i using Fin.lastCases <;> simp [sub])
    exact le.trans ((mul_one _).le.trans hom.totalDegree_le)
  have zQ : Q = 0 := by
    by_contra nz
    obtain ⟨u,ne⟩ := boundedPolynomialValue Q nz deg
    exact ne ((val _).trans (zero u))
  apply mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := k) (Fin.last n))
  apply MvPolynomial.funext
  intro y
  simp only [zero_mul,map_mul,eval_X,map_zero]
  by_cases z : y (Fin.last n) = 0
  · rw [z,mul_zero]
  let t := (y (Fin.last n))⁻¹
  have one : (t • y) (Fin.last n) = 1 := inv_mul_cancel₀ z
  have h := val (Fin.init (t • y))
  rw [zQ,map_zero,← one,Fin.snoc_init_self,hom.eval_smul] at h
  rw [(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d (inv_ne_zero z)),zero_mul]

/-- The interpolation matrix depends only on the number field, the
degree and the number of variables. Its constant precedes the form. -/
theorem affineChartGrid_height (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (P : Poly K (n+1)), P.IsHomogeneous d →
      coeffHeight P ≤ C * Height.mulHeight (fun u : Fin n → Fin (d+1) ↦ eval (affineChartGridPoint K u) P) := by
  classical
  let ι := Fin n → Fin (d+1)
  let V := homogeneousSubmodule (Fin (n+1)) K d
  let ev := LinearMap.pi fun u : ι ↦ (aeval (R := K) (affineChartGridPoint K u)).toLinearMap.comp V.subtype
  have inj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro p hp
    exact Subtype.ext (affineChartGrid_detects p.val p.property fun u ↦ congrFun (LinearMap.mem_ker.mp hp) u)
  obtain ⟨r,inv⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let D := (Finsupp.finite_of_degree_le (σ := Fin (n+1)) d).toFinset
  let extract := LinearMap.pi fun m : D ↦ ((lcoeff K m.val).comp V.subtype).comp r
  let A (j : D × ι) := extract.toMatrix' j.1 j.2
  let c := (Nat.card ι : ℝ)^Height.totalWeight K * Height.mulHeight A
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro P hom
  let p : V := ⟨P,hom⟩
  have support : P.support ⊆ D := by
    intro e he
    simpa only [D,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype e (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree he).trans hom.totalDegree_le
  have back : r (ev p) = p := congrArg (fun m : V →ₗ[K] V ↦ m p) inv
  have recovered : (fun j : D ↦ P.coeff j.val) = fun j ↦ ∑ i : ι, A (j,i) * ev p i := by
    funext j
    have value := congrFun (extract.toMatrix'_mulVec (ev p)) j
    change (∑ i : ι, A (j,i) * ev p i) = (r (ev p)).val.coeff j.val at value
    exact (value.trans (congrArg (fun q : V ↦ q.val.coeff j.val) back)).symm
  have height := Finsupp.mulHeight_eq_of_support_subset P.coeff D support
  change coeffHeight P = Height.mulHeight (fun j : D ↦ P.coeff j.val) at height
  rw [height,recovered]
  exact (Height.mulHeight_linearMap_apply_le A (ev p)).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Height.mulHeight_pos _).le)

end DimensionGrowth
