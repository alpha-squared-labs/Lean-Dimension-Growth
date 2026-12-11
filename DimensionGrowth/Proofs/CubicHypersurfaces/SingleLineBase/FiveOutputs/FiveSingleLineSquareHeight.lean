/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePolarFlag
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.SquarePolarFlagHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! On the common three-normal kernel every first polar of the original
cubic is a scalar times the square of the fourth normal coordinate. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

theorem axisPolar {F : Poly k n} {G : Poly k 4} (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4)
    (form : ∀ x, eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G)
    (x h : Vec k n) (zero : Fin.tail (L x).2=0) :
    eval x (polar F h)=((L x).2 0)^2*eval (Pi.single 0 1) (polar G (L h).2) := by
  let M := fiveSingleLineNormal G cubic
  let Q := ternarySquareCentreNormalForms k
  let P : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  let e : Vec k 4 := Pi.single 0 1
  let a := (L x).2 0
  have line : (L x).2=a • e := by
    funext i
    cases i using Fin.cases with
    | zero => simp [e,a]
    | succ i => simpa [e,Fin.tail] using congrFun zero i
  have form' (v) : eval v F=dot (L v).1 (M.mapValue (L v).2)+eval (L v).2 M.residual := by
    rw [fiveSingleLineNormal_value]; exact form v
  have base : M.mapValue (L x).2=0 := by
    rw [fiveSingleLineNormal_value,zero]
    funext i
    fin_cases i <;> simp [ternarySquareCentreMap]
  have van (i : Fin 5) : eval (L x).2 (polar (M.outputs i) (L h).2)=0 := by
    rw [eval_polar_eq_dot_gradient]
    have grad : gradientAt (M.outputs i) (L x).2=0 := by
      funext j
      change gradientAt (linearPullback P (Q.outputs i)) (L x).2 j=0
      rw [gradientAt_linearPullback,show P (L x).2=0 from zero]
      have kill (d : Fin 3) : gradientAt (Q.outputs i) 0 d=0 := by
        have hom : (pderiv d (Q.outputs i)).IsHomogeneous 1 := (Q.quadratic i).pderiv
        simpa [gradientAt] using hom.eval_smul (0:k) (0 : Vec k 3)
      simp only [kill,zero_mul,Finset.sum_const_zero]
    simp [grad,dot]
  rw [normalModel_basePolar M L form' _ _ base]
  simp only [van,mul_zero,Finset.sum_const_zero,zero_add]
  change eval (L x).2 (polar G (L h).2)=_
  rw [line,(cubicPolar_homogeneous cubic _).eval_smul]
  simp [e]

theorem freeSpace_axisSquareHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      let P := (LinearMap.funLeft K K Fin.succ).comp N
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
      u≠0 ∧
        planeHeight u.ker * planeHeight N.ker^2 ≤ C*coeffHeight F*planeHeight P.ker^2 := by
  obtain ⟨c,one,price⟩ := squarePolarFlag_height K n 0 3
  let topHeight := planeHeight (⊤ : Submodule K (Vec K n))
  refine ⟨c*topHeight,one_le_mul_of_one_le_of_one_le one (Height.one_le_mulHeight _),?_⟩
  intro F G L N P hom cubic smooth onto form
  let e : Vec K 4 := Pi.single 0 1
  let u := (dotProductEquiv K (Fin 4) (gradientAt G e)).comp N
  let w := (LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 0).comp N
  have g : gradientAt G e≠0 := fun z ↦ smooth ((cubicHessian_self_zero_iff cubic e).mp
    (by rw [cubicHessian_mul_self cubic,z,smul_zero]))
  obtain ⟨j,nj⟩ := Function.ne_iff.mp g
  obtain ⟨v,hv⟩ := onto (0,Pi.single j 1)
  have active : u v≠0 := by
    change gradientAt G e ⬝ᵥ (L v).2≠0
    simpa [hv] using nj
  obtain ⟨p,hp⟩ := onto (0,e)
  have mem : p∈P.ker := by
    change Fin.tail (L p).2=0
    rw [hp]
    exact funext fun i ↦ by simp [Fin.tail,e]
  have wp : w p=1 := by change (L p).2 0=1; simp [hp,e]
  have sur : Function.Surjective P := fun z ↦ by
    obtain ⟨x,hx⟩ := onto (0,Fin.cons 0 z)
    exact ⟨x,by change Fin.tail (L x).2=z; rw [hx];exact Fin.tail_cons ..⟩
  have d := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at d
  have dt := coordinateAnnihilator_rank (⊤ : Submodule K (Vec K n))
  rw [finrank_top,finrank_fin_fun] at dt
  have da := coordinateAnnihilator_rank P.ker
  have cut : P.ker ⊓ w.ker = N.ker := by
    ext x
    change (P x=0 ∧ w x=0) ↔ N x=0
    refine ⟨fun h ↦ funext fun i ↦ ?_,fun h ↦ ⟨?_,?_⟩⟩
    · cases i using Fin.cases with
      | zero => exact h.2
      | succ i => exact congrFun h.1 i
    · change Fin.tail (N x)=0
      rw [h]; rfl
    · exact congrFun h 0
  have read (h) : u h=eval e (polar G (L h).2) := by
    rw [eval_polar_eq_dot_gradient]
    change gradientAt G e ⬝ᵥ (L h).2 = (L h).2 ⬝ᵥ gradientAt G e
    exact dotProduct_comm _ _
  have est := price F ⊤ P.ker u w hom (by omega) (by omega) ⟨v,Submodule.mem_top,active⟩
    ⟨p,mem,wp.trans_ne one_ne_zero⟩ (fun h _ x hx ↦ by
      rw [read,mul_comm]
      exact axisPolar cubic L form x h hx)
  refine ⟨fun eq ↦ active (DFunLike.congr_fun eq v),?_⟩
  rw [inf_of_le_right le_top,cut] at est
  exact est.trans_eq (by dsimp only [topHeight]; ring)

end DimensionGrowth.FiveSingleLine
