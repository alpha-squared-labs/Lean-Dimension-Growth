/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourProjectedLevels
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentres
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryExceptionalOutputs
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.Algebra.MvPolynomial.Funext

/-! The generically finite alternative of the count for a maximal linear singular component,
expressed using the line omitted from the complete five-output system. Its complement is the case
where the omitted line lies in the radical of the image quadric. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K]

theorem projectionKernel (N : Matrix (Fin 4) (Fin 5) K) (onto : Function.Injective Nᵀ.mulVecLin) :
    Function.Surjective N.mulVecLin ∧ ∃ d : Vec K 5,d≠0 ∧ N.mulVecLin.ker=K ∙ d := by
  have rankN : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj onto,finrank_fin_fun]
  have range : N.mulVecLin.range=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_range_mulVecLin,rankN,finrank_fin_fun]
  have nk := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at nk
  have nullity : finrank K N.mulVecLin.ker=1 :=
    Nat.add_left_cancel (show 4+finrank K N.mulVecLin.ker=4+1 from nk)
  have nontrivial : N.mulVecLin.ker≠⊥ := by
    intro zero
    rw [zero,finrank_bot] at nullity
    contradiction
  obtain ⟨d,hd,nd⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
  refine ⟨LinearMap.range_eq_top.mp range,d,nd,Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ ?_)⟩
  · exact (Submodule.span_singleton_le_iff_mem ..).mpr hd
  · rw [finrank_span_singleton nd,nullity]

private theorem axisAnnihilator (w : Vec K 4) : ∃ c : Vec K 4,c≠0 ∧ c ⬝ᵥ w=0 := by
  let S := K ∙ w
  have sr : finrank K S≤1 := by
    by_cases hw : w=0
    · change finrank K (K ∙ w)≤1
      rw [hw,Submodule.span_zero_singleton,finrank_bot]
      decide
    · exact (finrank_span_singleton hw).le
  have dim := coordinateAnnihilator_rank S
  have live : coordinateAnnihilator S≠⊥ := by
    intro h
    rw [h,finrank_bot,add_zero] at dim
    omega
  obtain ⟨c,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  exact ⟨c,nc,(mem_coordinateAnnihilator S c).mp hc w (Submodule.mem_span_singleton_self _)⟩

private theorem linearFlag_pullback_nonzero (M : NormalForms K 4 4) (c : Vec K 4) (nc : c≠0) :
    aeval M.outputs (linForm c)≠0 := by
  intro zero
  have sum : ∑ i,c i • M.outputs i=0 := by
    simpa [linForm,Algebra.smul_def] using zero
  exact nc (funext ((Fintype.linearIndependent_iff.mp M.independent) c sum))

/-- If the projection direction is outside the quadric or has nonzero
polar, there is a dense open of finite fibres. The polynomial test
vanishes on the full conic axis as well as at every infinite fibre. -/
theorem projectedGenericallyFinite [Infinite K] (M : NormalForms K 4 4)
    (e : Vec K 4 ≃ₗ[K] Vec K 4) (A : Mat K 3) (sym : A.IsSymm)
    (N : Matrix (Fin 4) (Fin 5) K) (d : Vec K 5) (ker : N.mulVecLin.ker=K ∙ d)
    (onto : Function.Surjective N.mulVecLin) (out : ∀ x,M.mapValue (e x)=N.mulVecLin (planeConicFiveValues A x))
    (regular : completeRelation A d≠0 ∨ relationPolar A d≠0) : M.genericallyFinite := by
  let W := conicAxis N
  obtain ⟨c,nc,ann⟩ := axisAnnihilator W
  obtain ⟨R,right⟩ := N.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have rightInv (w : Vec K 4) : N.mulVecLin (R w)=w := DFunLike.congr_fun right w
  have evalLift (P : Poly K 4) (x : Vec K 4) :
      eval x (aeval M.outputs P)=eval (M.mapValue x) P := by
    change aeval (R:=K) x (aeval M.outputs P)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  have value (l x : Vec K 4) : eval x (linForm l)=l ⬝ᵥ x := by simp [linForm,dotProduct]
  have axisZero (u : K) : eval (u • W) (linForm c)=0 := by
    rw [value,dotProduct_smul,ann,smul_zero]
  have conclude (P : Poly K 4) (live : aeval M.outputs P≠0)
      (cuts : ∀ w : Vec K 4,eval w P≠0 →
        completeRelation A d≠0 ∨ relationPolar A d (R w)≠0 ∨ completeRelation A (R w)≠0) :
      M.genericallyFinite := by
    let G := P*linForm c
    have nG : aeval M.outputs G≠0 := by
      rw [map_mul]
      exact mul_ne_zero live (linearFlag_pullback_nonzero M c nc)
    refine ⟨G,?_,?_⟩
    · by_contra! dead
      apply nG
      apply MvPolynomial.funext
      intro x
      rw [evalLift,map_zero,dead]
    intro w hw
    have good : eval w P≠0 ∧ eval w (linForm c)≠0 := by
      simpa only [G,map_mul,mul_ne_zero_iff] using hw
    apply Set.Finite.of_injOn (f:=e.symm) _ e.symm.injective.injOn
      (projectedLevel_finite A sym N d (R w) ker (cuts w good.1))
    intro x hx
    have eq : M.mapValue x=w := hx
    have read := out (e.symm x)
    rw [e.apply_symm_apply,eq,←rightInv w] at read
    refine ⟨?_,read.symm⟩
    intro zero
    let X := e.symm x
    have plane : Fin.cons 0 (Fin.tail X)=X := zero ▸ Fin.cons_self_tail X
    have axis : w=quad A (Fin.tail X) • W := by
      calc
        w = M.mapValue x := eq.symm
        _ = N.mulVecLin (planeConicFiveValues A X) := by rw [←e.apply_symm_apply x];exact out _
        _ = N.mulVecLin (planeConicFiveValues A (Fin.cons 0 (Fin.tail X))) := by rw [plane]
        _ = quad A (Fin.tail X) • W := by rw [complete_onPlane,map_smul];rfl
    exact good.2 (axis ▸ axisZero _)
  by_cases anisotropic : completeRelation A d≠0
  · exact conclude 1 (by simp) (fun _ _ ↦ Or.inl anisotropic)
  have quadZero : completeRelation A d=0 := not_ne_iff.mp anisotropic
  have polarLive : relationPolar A d≠0 := regular.resolve_left anisotropic
  let L := (relationPolar A d).comp R
  have live : L≠0 := by
    intro dead
    apply polarLive
    apply LinearMap.ext
    intro x
    change relationPolar A d x=0
    let y := R (N.mulVecLin x)
    have hy : x-y∈N.mulVecLin.ker := by
      change N.mulVecLin (x-y)=0
      rw [map_sub,rightInv,sub_self]
    rw [ker] at hy
    obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp hy
    have valueY : relationPolar A d y=0 := DFunLike.congr_fun dead (N.mulVecLin x)
    have diff := congrArg (relationPolar A d) hu
    rw [map_smul,completeRelation_polar_self,quadZero,mul_zero,smul_zero,map_sub,valueY,sub_zero] at diff
    exact diff.symm
  let q := (dotProductEquiv K (Fin 4)).symm L
  have nq : q≠0 := fun hz ↦ live ((dotProductEquiv K (Fin 4)).symm.injective (hz.trans (map_zero _).symm))
  apply conclude (linForm q) (linearFlag_pullback_nonzero M q nq)
  intro w hw
  apply Or.inr ∘ Or.inl
  rw [value] at hw
  have qeq : q ⬝ᵥ w=L w := DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply L) w
  exact qeq ▸ hw

end DimensionGrowth.PlaneConicFour
