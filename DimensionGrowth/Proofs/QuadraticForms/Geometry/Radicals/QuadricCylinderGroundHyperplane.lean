/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricCylinderAxis
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricCylinderSurfaceTrace
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedGroundIsotropic
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A point of the marked hyperplane where the quadratic is nonzero
and any isotropic direction on that hyperplane suffice for the
original ternary trace bound. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricSignedLevelSum_groundHyperplane (D : ℕ) : ∃ (K : ℝ) (p : ℕ),0<K ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p < ringChar k →
    ∀ (Q : Poly k 3) (P : Poly k 4),Q.IsHomogeneous 2 → P.totalDegree≤D →
    ∀ (g v : Vec k 3),g≠0 → g 0=0 → eval g Q=0 → v 0=0 → eval v Q≠0 →
    ∀ (μ u d : k) (ψ : AddChar k ℂ),ψ≠1 → ‖quadricSignedLevelSum (Q-C μ) P u d ψ‖≤K*residueSize k^(3/2:ℝ) := by
  obtain ⟨A,p,ap,slope⟩ := quadricSignedLevelSum_groundIsotropic D
  obtain ⟨B,q,bp,cylinder⟩ := quadricSignedLevelSum_binaryChart D
  refine ⟨max A B,max p q,ap.trans_le (le_max_left ..),?_⟩
  intro k _ _ _ char Q P hom pd g v ng head iso v0 live μ u d ψ nt
  have nn : 0≤residueSize k^(3/2:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases null : (quadricHessian k 3 Q)*ᵥg=0
  swap
  · obtain ⟨h,touch⟩ : ∃ h : Vec k 3,((quadricHessian k 3 Q)*ᵥg) ⬝ᵥ h≠0 := by
      by_contra! killed
      exact null (dotProduct_eq_zero _ killed)
    have smooth : eval (h+g) Q≠eval h Q := by
      rw [quadric_normalIncrement hom,iso,add_zero]
      intro eq;exact touch (by linear_combination eq)
    exact (slope k (by omega) Q P hom pd g h head iso smooth μ u d ψ nt).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) nn)
  obtain ⟨W,a,b,c,nc,wy,compat⟩ := ternaryQuadric_nullCylinder Q hom g v ng head iso null v0 live
  let R := linearPullback W.toLinearMap Q
  have val (t : Vec k 3) : eval t R=eval (W t) Q := eval_linearPullback ..
  let E := splitEndpointCoordinates k 3 1
  let L := (E.trans (W.prodCongr (LinearEquiv.refl k (Vec k 1)))).trans E.symm
  let P' := linearPullback L.toLinearMap P
  have frame (t : Vec k 3) (v : Vec k 1) : L (Fin.append t v)=Fin.append (W t) v := by
    change E.symm ((W.prodCongr (LinearEquiv.refl k (Vec k 1))) (E (E.symm (t,v))))=_
    rw [E.apply_symm_apply]
    rfl
  have snoc (t : Vec k 3) (y : k) : L (Fin.snoc t y)=Fin.snoc (W t) y := by
    have app (x : Vec k 3) : Fin.snoc x y=Fin.append x (fun _ : Fin 1 ↦ y) := by funext i;fin_cases i <;> rfl
    rw [app,app,frame]
  have orig : quadricSignedLevelSum (Q-C μ) P u d ψ=quadricSignedLevelSum (R-C μ) P' u d ψ := by
    rw [quadricSignedLevelSum,←W.toEquiv.sum_comp,quadricSignedLevelSum]
    apply Finset.sum_congr rfl
    intro t _
    change (if W t 0≠0 ∧ eval (W t) (Q-C μ)=0 ∧ W t 0+u≠0 ∧ W t 0+d≠0 then _ else 0)=_
    simp only [LinearEquiv.coe_toEquiv,wy,map_sub,eval_C,val,P',eval_linearPullback,LinearEquiv.coe_toLinearMap,snoc]
  rw [orig]
  have row := cylinder k ((le_max_right ..).trans_lt char) (R-C μ) P' ((linearPullback_totalDegree_le ..).trans pd)
    (2*c) b (b^2-4*c*a) (4*c*μ) u d (mul_ne_zero (NeZero.ne (2:k)) nc)
    (fun y z w ↦ by rw [map_sub,eval_C,sub_eq_zero,val];exact compat y z w μ) ψ nt
  exact row.trans (mul_le_mul_of_nonneg_right (le_max_right ..) nn)

end DimensionGrowth
