/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedSlopeSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveIsotropicSlope
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection

/-! A smooth isotropic direction in the first-normal hyperplane gives
the signed normal surface bound for every additive polynomial on the
inverse graph, in the original normal coordinates. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricSignedLevelSum_groundIsotropic (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p < ringChar k →
    ∀ (Q : Poly k 3) (P : Poly k 4),Q.IsHomogeneous 2 → P.totalDegree≤D →
    ∀ (g h : Vec k 3),g 0=0 → eval g Q=0 → eval (h+g) Q≠eval h Q →
    ∀ (μ u d : k) (ψ : AddChar k ℂ),ψ≠1 → ‖quadricSignedLevelSum (Q-C μ) P u d ψ‖≤A*residueSize k^(3/2:ℝ) := by
  obtain ⟨A,p,ap,slopes⟩ := quadricSignedLevelSum_of_slopes D
  refine ⟨A,p,ap,?_⟩
  intro k _ _ _ char Q P qh pd g h head iso smooth μ u d ψ nt
  have nz : g≠0 := fun hz ↦ smooth (by rw [hz,add_zero])
  obtain ⟨W,wy,wg⟩ := normalLastAxis g head nz
  let e : Vec k 3 := ![0,0,1]
  let R := linearPullback W.toLinearMap Q
  have rh := homogeneous_linearPullback W.toLinearMap qh
  have val (t : Vec k 3) : eval t R=eval (W t) Q := eval_linearPullback ..
  have re : eval e R=0 := by rw [val,show W e=g from wg,iso]
  have active : (quadricHessian k 3 R)*ᵥe≠0 := by
    intro dead
    have phase := quadric_normalIncrement rh (W.symm h) e
    change eval (W.symm h+e) R=eval (W.symm h) R+((quadricHessian k 3 R)*ᵥe) ⬝ᵥ (W.symm h)+eval e R at phase
    rw [dead,zero_dotProduct,re,add_zero,add_zero,val,val,map_add,W.apply_symm_apply,show W e=g from wg] at phase
    exact smooth phase
  obtain ⟨κ,δ,count,level⟩ := normalIsotropic_slope R rh re active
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
  exact slopes k char (R-C μ) P' ((linearPullback_totalDegree_le ..).trans pd) u d μ κ δ count
    (fun y s w ↦ by rw [map_sub,eval_C,sub_eq_zero,level]) ψ nt

end DimensionGrowth
