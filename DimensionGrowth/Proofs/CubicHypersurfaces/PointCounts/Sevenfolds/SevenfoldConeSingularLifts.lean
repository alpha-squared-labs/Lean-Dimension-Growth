/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeJacobian
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalConeReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGradientLevels
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! At every point of the base line the residual gradient is a scalar
multiple of the fourth quadratic gradient. A shift in the fourth free
coefficient lifts each such normal point to the singular locus. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n t f : ℕ}

private theorem normalModel_basePolar [Infinite k] {F : Poly k n} (M : NormalForms k t f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k t)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (x v : Vec k n) (base : M.mapValue (L x).2=0) :
    eval x (polar F v)=(∑ i,(L x).1 i*eval (L x).2 (polar (M.outputs i) (L v).2))+
      eval (L x).2 (polar M.residual (L v).2) := by
  let D : Derivation k (Poly k n) (Poly k n) := ∑ i,v i • pderiv i
  have der (P : Poly k n) : D P=polar P v := by simp [D,polar]
  let T := (LinearMap.snd k (Vec k f) (Vec k t)).comp L
  let a (i : Fin f) := (LinearMap.proj i).comp ((LinearMap.fst k (Vec k f) (Vec k t)).comp L)
  have formula : F=(∑ i,functionalPolynomial (a i)*linearPullback T (M.outputs i))+linearPullback T M.residual := by
    apply MvPolynomial.funext
    intro y
    simp only [map_add,map_sum,map_mul,eval_functionalPolynomial,eval_linearPullback]
    exact values y
  have empty (i) : eval (T x) (M.outputs i)=0 := congrFun base i
  rw [←der,formula,map_add,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul]
  simp only [map_add,map_sum,der,polar_linearPullback,map_mul,
    eval_functionalPolynomial,eval_linearPullback,empty,zero_mul,add_zero]
  rfl

namespace BinaryVeroneseFrame
variable [IsAlgClosed k] [CharZero k] {M : NormalForms k 4 4}

/-- The residual gradient annihilates the entire polar hyperplane
of the fourth output at every normal base point. This also holds at
the origin. -/
theorem residualAtBase {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (D : BinaryVeroneseFrame M) (model : M.hasModel F)
    (w : Vec k 4) (mem : w∈D.W) :
    ∃ c : k,∀ z,eval w (polar M.residual z)=c*((D.A*ᵥw) ⬝ᵥ z) := by
  let q := dotProductEquiv k (Fin 4) (D.A*ᵥw)
  let g := dotProductEquiv k (Fin 4) (gradientAt M.residual w)
  have val (z : Vec k 4) : eval w (polar M.residual z)=g z :=
    (eval_polar_eq_dot_gradient ..).trans (dotProduct_comm ..)
  have offBase (z : Vec k 4) (off : z∉D.W) (orth : z∈q.ker) : g z=0 := by
    obtain ⟨j,active⟩ : ∃ j,M.mapValue z j≠0 := by
      by_contra! vanish
      have x := vanish 0
      have y := vanish 3
      change eval z (M.outputs 0)=0 at x
      change eval z (M.outputs 3)=0 at y
      rw [D.first,map_mul,eval_C,map_pow] at x
      rw [D.last,map_mul,eval_C,map_pow] at y
      have z₀ : eval z (linForm (D.B 0))=0 := by
        by_contra p; exact mul_ne_zero D.scale_ne (pow_ne_zero _ p) x
      have z₁ : eval z (linForm (D.B 1))=0 := by
        by_contra p; exact mul_ne_zero D.scale_ne (pow_ne_zero _ p) y
      apply off
      change D.B*ᵥz=0
      funext i
      fin_cases i
      · simpa [linForm,Matrix.mulVec,dotProduct] using z₀
      · simpa [linForm,Matrix.mulVec,dotProduct] using z₁
    rw [←val]
    exact normalModel_baseDirectionResidual hom on M model z w j active (D.jacobianOffBase z off)
      (D.tangentOnBase z w mem orth) (D.base w mem)
  have inside : ∃ y∈q.ker,y∉D.W := by
    by_contra! small
    have size := q.finrank_range_add_finrank_ker
    have low := Submodule.finrank_le q.range
    have cap := Submodule.finrank_mono (show q.ker≤D.W from small)
    rw [D.dimension] at cap
    rw [finrank_self] at low
    rw [finrank_fin_fun] at size
    omega
  obtain ⟨y,hy,off⟩ := inside
  have sub : q.ker≤g.ker := by
    intro z hz
    by_cases memz : z∈D.W
    · have outside : y+z∉D.W := fun h ↦ off (by simpa only [add_sub_cancel_right] using D.W.sub_mem h memz)
      have both := offBase (y+z) outside (q.ker.add_mem hy hz)
      rw [map_add,offBase y off hy,zero_add] at both
      exact both
    · exact offBase z memz hz
  have span : g∈k ∙ q := by
    have h := mem_span_of_iInf_ker_le_ker (L:=fun _ : Unit ↦ q) (K:=g) (by simpa using sub)
    simpa using h
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp span
  exact ⟨c,fun z ↦ (val z).trans (DFunLike.congr_fun eq.symm z)⟩

/-- All three unconstrained free coefficients can be prescribed, as
can the original vertex variables. Only the coefficient of the last
independent quadric is adjusted. -/
theorem singularLift {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (D : BinaryVeroneseFrame M)
    (L : Vec k n →ₗ[k] Vec k 4×Vec k 4) (onto : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (h : Vec k n) (lift : L h=(Pi.single 2 1,0)) (x : Vec k n) (mem : (L x).2∈D.W) :
    ∃ s : k,x+s • h∈singularCone F := by
  let w := (L x).2
  obtain ⟨c,all⟩ := D.residualAtBase hom on ⟨L,onto,values⟩ w mem
  let s := -c-(L x).1 2
  let y := x+s • h
  have norm : (L y).2=w := by simp [y,w,lift]
  have coeff : (L y).1 2= -c := by simp [y,s,lift]
  have deriv (v : Vec k n) : eval y (polar F v)=0 := by
    rw [normalModel_basePolar M L values y v (norm ▸ D.base w mem),norm,all]
    let z := (L v).2
    have baseNormals : ∀ i : Fin 4,i≠2 → eval w (polar (M.outputs i) z)=0 := by
      have first := D.B.mulVecLin.mem_ker.mp mem
      have factors (a b : Fin 2) : eval w (polar (C D.scale*linForm (D.B a)*linForm (D.B b)) z)=0 := by
        rw [eval_polar_eq_dot_gradient]
        change ∑ i,z i*eval w (pderiv i _)=0
        have zero (a : Fin 2) : eval w (linForm (D.B a))=0 := by
          simpa [linForm,Matrix.mulVec,dotProduct] using congrFun first a
        simp [zero]
      intro i ne
      fin_cases i
      · change eval w (polar (M.outputs 0) z)=0
        simpa only [D.first,pow_two,mul_assoc] using factors 0 0
      · change eval w (polar (M.outputs 1) z)=0
        simpa only [D.middle] using factors 0 1
      · exact False.elim (ne rfl)
      · change eval w (polar (M.outputs 3) z)=0
        simpa only [D.last,pow_two,mul_assoc] using factors 1 1
    rw [Finset.sum_eq_single 2 (fun i _ hi ↦ by rw [baseNormals i hi,mul_zero]) (by simp),coeff,
      D.lastDerivative]
    have sym := (quadricHessian_spec (M.quadratic 2)).1
    have commuting : (D.A*ᵥz) ⬝ᵥ w=(D.A*ᵥw) ⬝ᵥ z :=
      (dotProduct_comm ..).trans (sym.dotProduct_mulVec_comm.trans (dotProduct_comm ..))
    change -c*((D.A*ᵥz) ⬝ᵥ w)+c*((D.A*ᵥw) ⬝ᵥ z)=0
    rw [commuting]; ring
  have dp (i : Fin n) : eval y (pderiv i F)=0 := by
    have test := deriv (Pi.single i 1)
    simpa [polar,Pi.single_apply,ite_smul] using test
  refine ⟨s,?_,dp⟩
  have euler := congrArg (eval y) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,dp,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,Nat.cast_ofNat] at euler
  exact (mul_eq_zero.mp euler.symm).resolve_left (by norm_num)

end BinaryVeroneseFrame
end DimensionGrowth
