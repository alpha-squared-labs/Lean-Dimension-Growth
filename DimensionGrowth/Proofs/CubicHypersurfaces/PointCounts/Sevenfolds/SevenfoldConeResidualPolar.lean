/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeBaseLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalFibreLines
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalBaseChords
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! The residual cubic is also constrained by the fibre line.
When the Jacobian direction is a base point (the double zero of the
restricted quadratic), its residual gradient annihilates the original
normal point. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n t f : ℕ}

theorem normalModel_baseDirectionResidual {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k t f) (model : M.hasModel F)
    (z w : Vec k t) (j : Fin f) (active : M.mapValue z j≠0) (rank : 3≤(jacobian M.outputs z).rank)
    (tangent : ∀ i,eval z (polar (M.outputs i) w)=0) (base : M.mapValue w=0) :
    eval w (polar M.residual z)=0 := by
  obtain ⟨L,onto,values⟩ := model
  change ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual at values
  obtain ⟨x,norm,root,_⟩ := normalModel_mixedHessian_atNormal hom M L onto values id j z active
  obtain ⟨v,hv⟩ := onto ((0 : Vec k f),w)
  have vnorm : (L v).2=w := congrArg Prod.snd hv
  have self := maximalMixed_hessianOnKernel hom on M L onto values x v root (norm ▸ rank)
    (by simpa only [norm,vnorm] using tangent)
  have constant (a : k) : M.mapValue (z+a • w)=M.mapValue z := funext fun i ↦ by
    change eval (z+a • w) (M.outputs i)=eval z (M.outputs i)
    have eq := quadratic_value_on_tangent (M.quadratic i) z w (tangent i) 1 a
    simpa only [one_smul,one_pow,one_mul,show eval w (M.outputs i)=0 from congrFun base i,mul_zero,add_zero] using eq
  have plus : M.mapValue (z+w)=M.mapValue z := by simpa only [one_smul] using constant 1
  have minus : M.mapValue (z-w)=M.mapValue z := by simpa only [neg_one_smul,sub_eq_add_neg] using constant (-1)
  have chord := cubic_chordHessian hom x v
  have residual := cubic_chordHessian M.cubic z w
  simp only [self,add_zero,values,map_add,map_sub,hv,Prod.snd_add,Prod.snd_sub,Prod.fst_add,Prod.fst_sub,
    norm,sub_zero,plus,minus] at chord
  have flat : w ⬝ᵥ hessian M.residual z *ᵥ w=0 := by linear_combination chord-residual
  rw [cubicHessian_triple_swap M.cubic,cubicHessian_mul_self M.cubic,dotProduct_smul,smul_eq_mul] at flat
  exact (eval_polar_eq_dot_gradient M.residual z w).trans ((mul_eq_zero.mp flat).resolve_left (by norm_num))

end DimensionGrowth
