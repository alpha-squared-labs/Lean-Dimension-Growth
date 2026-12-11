/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryResidual
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRationalModels
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The zero residual in the endpoint incidence estimates for quadratic outputs gives the sharp
projective estimate over the original number field. The remaining rational models of
`Claim.descendedSingularPlane` consist of those with a geometric base line and the two active
residuals. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

/-- Extension of the given normal system, including its residual cubic. -/
@[expose] def NormalForms.geometricModel (H : NormalForms k t f) : NormalForms (Alg k) t f where
  outputs i := geometric (H.outputs i)
  quadratic i := (H.quadratic i).map _
  independent := by
    let e := algebraTensorAlgEquiv (σ:=Fin t) k (Alg k)
    have ind := (Module.Flat.linearIndependent_one_tmul (S:=Alg k) H.independent).map'
      e.toLinearEquiv.toLinearMap e.toLinearEquiv.ker
    simpa [e,Function.comp_def,geometric] using ind
  residual := geometric H.residual
  cubic := H.cubic.map _

/-- The original rectangular quotient and polynomial identity extend
to the algebraic closure; ambient vertex variables are permitted. -/
theorem NormalForms.geometricModel_hasModel [Infinite k] (H : NormalForms k t f)
    {F : Poly k n} (model : H.hasModel F) : H.geometricModel.hasModel (geometric F) := by
  obtain ⟨L,onto,form⟩ := model
  let E := splitEndpointCoordinates k f t
  let V := E.symm.toLinearMap.comp L
  let A := V.toMatrix'
  have coords (x : Vec k n) : E (A*ᵥx)=L x := by rw [V.toMatrix'_mulVec];exact E.apply_symm_apply _
  have eq : F=normalFramePolynomial A H.outputs H.residual := by
    apply MvPolynomial.funext
    intro x
    rw [normalFramePolynomial_eval,show front (n:=t) (A*ᵥx)=(L x).1 from congrArg Prod.fst (coords x),
      show back (m:=f) (A*ᵥx)=(L x).2 from congrArg Prod.snd (coords x)]
    exact form x
  let K := Alg k
  let phi := algebraMap k K
  let B := (A.map phi).mulVecLin
  let T := splitEndpointCoordinates K f t
  refine ⟨T.toLinearMap.comp B,T.surjective.comp (geometricQuotient_surjective V (E.symm.surjective.comp onto)),
    fun x ↦ ?_⟩
  change eval x (map phi F)=_
  rw [eq,normalFramePolynomial_map,normalFramePolynomial_eval]
  rfl

/-- Failure of generic finiteness after scalar extension forces the
ternary-square alternative over the field of presentation itself. -/
theorem sixQuaternary_groundSmallImage [CharZero k] (H : NormalForms k 4 6)
    (small : ¬H.geometricModel.genericallyFinite) : ¬H.genericallyFinite := by
  apply (sixQuaternary_not_genericallyFinite_iff H).mpr
  apply sixQuaternary_smallRank_square H
  intro x
  by_contra! big
  let phi := algebraMap k (Alg k)
  let y := extendVec phi x
  have entries : jacobian H.geometricModel.outputs y=(jacobian H.outputs x).map phi := by
    ext i j
    change eval y (pderiv j (map phi (H.outputs i)))=phi (eval x (pderiv j (H.outputs i)))
    rw [pderiv_map]
    exact (MvPolynomial.map_eval phi x _).symm
  apply small (normalForms_genericallyFinite_of_rank _ ⟨y,?_⟩)
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (jacobian H.outputs x) 4).mp (by omega)
  rw [entries,flagFrame_rank_iff_minor]
  exact ⟨a,b,((phi.map_det _).symm.trans_ne ((map_ne_zero phi).mpr minor))⟩

/-- At one nonzero normal base vector, test the original residual and
its first partials. Their simultaneous vanishing gives `Claim.sixIndependentTernaryQuadrics`'s sharp
bound for all heights over each fixed number field. -/
theorem sixQuaternary_singularResidual_sharp (ternary : Claim.sixIndependentTernaryQuadrics)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ ∃ H : NormalForms K 4 6,H.hasModel F ∧ ¬H.geometricModel.genericallyFinite ∧
      ∃ p : Vec K 4,p≠0 ∧ H.mapValue p=0 ∧ p∈singularCone H.residual) := by
  obtain ⟨C,pos,count⟩ := ternary K n
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨H,model,small,p,np,zero,sing⟩
  obtain ⟨N,present⟩ := sixQuaternary_singularResidual_ternary H model (sixQuaternary_groundSmallImage H small) np zero sing
  exact count F geo B two ⟨N.geometricModel,N.geometricModel_hasModel present,trivial⟩

/-- With `Claim.finiteBaseSixOutputs` and `Claim.sixIndependentTernaryQuadrics` available,
`Claim.descendedSingularPlane` requires just the base-line models and the two explicit nonzero
residuals, all in rational frames. -/
theorem descendedSingularPlane_of_baseLine_and_activeResidual
    (finiteBase : Claim.finiteBaseSixOutputs) (ternary : Claim.sixIndependentTernaryQuadrics)
    (baseLine : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), sharp K n (fun F _ ↦
      ∃ H : NormalForms K 4 6,H.hasModel F ∧ H.geometricModel.base.Infinite))
    (active : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), sharp K n (fun F _ ↦
      quaternaryTernaryActiveResidual F)) : Claim.descendedSingularPlane := by
  intro K _ _ n
  obtain ⟨A,a,finiteCount⟩ := finiteBase K n
  obtain ⟨C,c,ternaryCount⟩ := ternary K n
  obtain ⟨D,d,lineCount⟩ := baseLine K n
  obtain ⟨E,e,activeCount⟩ := active K n
  let V := A+C+D+E
  refine ⟨V,by dsimp [V];positivity,?_⟩
  rintro F geo B two ⟨H,model⟩
  have lift (u : ℝ) (le : u≤V) (bound : CardBound (atHeight (hypersurface F) B) (u*B^((n:ℝ)-2+0))) :
      CardBound (atHeight (hypersurface F) B) (V*B^((n:ℝ)-2+0)) :=
    bound.weaken (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (by linarith) _))
  by_cases finite : H.geometricModel.base.Finite
  · by_cases gen : H.geometricModel.genericallyFinite
    · exact lift A (by dsimp [V];linarith) (finiteCount F geo B two ⟨H,model,H.geometricModel,fun _ ↦ rfl,finite,gen⟩)
    · rcases sixQuaternary_smallImage_cases H model (sixQuaternary_groundSmallImage H gen) with ⟨N,present⟩ | residual
      · exact lift C (by dsimp [V];linarith) (ternaryCount F geo B two ⟨N.geometricModel,N.geometricModel_hasModel present,trivial⟩)
      · exact lift E (by dsimp [V];linarith) (activeCount F geo B two residual)
  · exact lift D (by dsimp [V];linarith) (lineCount F geo B two ⟨H,model,finite⟩)

end DimensionGrowth
