/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineSingularPlanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNormalFormNormalization
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FullImageFiniteFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseChartFiniteness
import Mathlib.Algebra.MvPolynomial.Funext

/-! Rational pivot charts for the positive-dimensional base branch of `Claim.descendedSingularPlane`.
The geometric base may have an extra isolated point, and the cubic may
admit more than one maximal singular plane. All normalized charts with
the same prescribed pivots still form a finite set. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {t f n : ℕ}

namespace NormalForms

theorem genericallyFinite_changeOutputCoordinates (M N : NormalForms k t f)
    (T : Vec k t ≃ₗ[k] Vec k t) (D : Vec k f ≃ₗ[k] Vec k f)
    (values : ∀ x,N.mapValue x=D (M.mapValue (T x))) (gen : M.genericallyFinite) :
    N.genericallyFinite := by
  obtain ⟨g,⟨x,nz⟩,finite⟩ := gen
  refine ⟨linearPullback D.symm.toLinearMap g,⟨T.symm x,?_⟩,fun y hy ↦ ?_⟩
  · simpa only [eval_linearPullback,values,T.apply_symm_apply,LinearEquiv.coe_toLinearMap,D.symm_apply_apply] using nz
  · have fy := finite (D.symm y) (by simpa only [eval_linearPullback,LinearEquiv.coe_toLinearMap] using hy)
    apply (fy.preimage T.injective.injOn).subset
    intro x hx
    change M.mapValue (T x)=D.symm y
    apply D.injective
    rw [D.apply_symm_apply]
    exact (values x).symm.trans hx

end NormalForms

/-- Before reduction at a prime the infinite-base six-output map has a
nonempty principal open, in output coordinates, with finite fibres. -/
theorem sixQuaternary_infiniteBase_genericallyFinite [IsAlgClosed k] [CharZero k] (M : NormalForms k 4 6)
    (inf : M.base.Infinite) : M.genericallyFinite := by
  obtain ⟨T,A,N,one,output,values,_⟩ := sixQuaternary_infiniteBase_adapted M inf
  obtain ⟨p,_,rk⟩ := baseLineQuotient_jacobian_full N A one output
  apply N.genericallyFinite_changeOutputCoordinates M T.symm (LinearEquiv.refl k _) _
    (normalForms_genericallyFinite_of_rank N ⟨p,rk.ge⟩)
  intro x
  change M.mapValue x=N.mapValue (T.symm x)
  rw [values,T.apply_symm_apply]

/-- The complete set of normalized pivot data is finite once one
infinite-base presentation of this cubic is known. The other frames can
have any base locus and any residual cubic. -/
theorem sixQuaternary_infiniteBase_chartData_finite [IsAlgClosed k] [NeZero (2:k)]
    {F : Poly k n} (H : NormalForms k 4 6) (model : H.hasModel F) (inf : H.base.Infinite)
    (u : Fin 4 → Fin n) (v : Fin 6 → Fin n) :
    {z : Matrix (Fin (6+4)) (Fin n) k × (Fin 6 → Poly k 4) × Poly k 4 |
      normalFramePivot z.1 u v ∧ Function.Surjective z.1.mulVecLin ∧
      F=normalFramePolynomial z.1 z.2.1 z.2.2 ∧ ∃ M : NormalForms k 4 6,
        (∀ i,M.outputs i=z.2.1 i) ∧ M.residual=z.2.2}.Finite := by
  have finite := (sixQuaternary_infiniteBase_singularPlanes H model inf).2
  apply finite.of_injOn (f:=fun a ↦ (frameNormalMap a.1).ker)
  · rintro a ⟨_,sur,eq,M,out,res⟩
    exact (finiteBase_frameKernel (F:=F) a.1 M sur (by rw [funext out,res];exact eq)).2
  · rintro a ⟨pa,_,ea,M,hq,_⟩ b ⟨pb,_,eb,_⟩ same
    have ind : LinearIndependent k a.2.1 := (funext hq) ▸ M.independent
    obtain ⟨ma,qu,re⟩ := normalFramePivot_unique a.1 b.1 u v pa pb _ _ _ _ ind same (ea.symm.trans eb)
    exact Prod.ext ma (Prod.ext qu re)

/-- Pivot normalization preserves the marked ground-field plane. The
geometric residual differs by exactly the displayed linear shear, so
marked conditions depending on the residual can be transported. -/
theorem sixQuaternary_normalizedFrameWithShear [Infinite k] {F : Poly k n} (H : NormalForms k 4 6)
    (model : H.hasModel F) :
    ∃ (u : Fin 4 → Fin n) (v : Fin 6 → Fin n) (R : Matrix (Fin (6+4)) (Fin n) k) (N : NormalForms k 4 6),
      normalFramePivot R u v ∧ Function.Surjective R.mulVecLin ∧ F=normalFramePolynomial R N.outputs N.residual ∧
      ∃ (T : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4) (D : Vec (Alg k) 6 ≃ₗ[Alg k] Vec (Alg k) 6)
        (J : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 6),
        (∀ x,N.geometricModel.mapValue x=D (H.geometricModel.mapValue (T x))) ∧
        ∀ x,eval x N.geometricModel.residual=dot (J x) (H.geometricModel.mapValue (T x))+eval (T x) H.geometricModel.residual := by
  obtain ⟨L,onto,values⟩ := model
  let E := splitEndpointCoordinates k 6 4
  let P := E.symm.toLinearMap.comp L
  let A := P.toMatrix'
  have ontoA : Function.Surjective A.mulVecLin := by
    rw [show A.mulVecLin=P from LinearMap.mulVecLin_toMatrix' P]
    exact E.symm.surjective.comp onto
  have eq : F=normalFramePolynomial A H.outputs H.residual := by
    apply MvPolynomial.funext
    intro x
    have read : E (A *ᵥ x)=L x := (congrArg E (P.toMatrix'_mulVec x)).trans (E.apply_symm_apply _)
    rw [normalFramePolynomial_eval]
    rw [show front (n:=4) (A *ᵥ x)=(L x).1 from congrArg Prod.fst read,
      show back (m:=6) (A *ᵥ x)=(L x).2 from congrArg Prod.snd read]
    exact values x
  obtain ⟨u,v,R,S,B,T,su,tu,sur,pivot,blocks⟩ := normalFramePivots_exist A ontoA
  obtain ⟨N,ground,_,phase⟩ := H.changeBlocks S B T su tu
  let φ := algebraMap k (Alg k)
  let U := S.map φ
  let V := T.map φ
  have unit {d : ℕ} (W : Mat k d) (h : IsUnit W.det) : IsUnit (W.map φ).det :=
    (show φ W.det=(W.map φ).det from φ.map_det W) ▸ h.map φ
  have iso {d : ℕ} (W : Mat (Alg k) d) (h : IsUnit W.det) : Function.Bijective W.mulVecLin :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h),
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h)⟩
  let T' := LinearEquiv.ofBijective V.mulVecLin (iso V (unit T tu))
  let D := LinearEquiv.ofBijective Uᵀ.mulVecLin (iso Uᵀ (U.isUnit_det_transpose (unit S su)))
  obtain ⟨C,q,vals,_⟩ := H.geometricModel.changeBlocks U (B.map φ) V (unit S su) (unit T tu)
  have poly (i) : C.outputs i=N.geometricModel.outputs i := by
    change C.outputs i=map φ (N.outputs i)
    rw [q,ground,NormalForms.changedOutput_map]
    rfl
  have out (x) : N.geometricModel.mapValue x=D (H.geometricModel.mapValue (T' x)) := by
    rw [show N.geometricModel.mapValue x=C.mapValue x from funext fun i ↦ congrArg (eval x) (poly i).symm]
    exact vals x
  have residual : N.residual=NormalForms.changedResidual B T H.outputs H.residual := by
    apply MvPolynomial.funext
    intro x
    rw [NormalForms.changedResidual_vals]
    simpa [dot,NormalForms.mapValue] using (phase 0 x).symm
  have geomResidual : N.geometricModel.residual=NormalForms.changedResidual (B.map φ) V
      H.geometricModel.outputs H.geometricModel.residual := by
    change map φ N.residual=_
    rw [residual]
    simp only [NormalForms.changedResidual,map_add,map_sum,map_mul,normalFrameEntry,linearPullback_baseChange,
      Matrix.toMatrix'_mulVecLin,MvPolynomial.map_C,MvPolynomial.map_X]
    rfl
  refine ⟨u,v,R,N,pivot,sur,?_,T',D,(B.map φ).mulVecLin,out,?_⟩
  · apply MvPolynomial.funext
    intro z
    rw [eq,normalFramePolynomial_eval,normalFramePolynomial_eval,(blocks z).1,(blocks z).2]
    exact phase _ _
  · intro x
    rw [geomResidual,NormalForms.changedResidual_vals]
    rfl

/-- The positive-base rational chart after normalizing its free and
normal columns. All coefficients of the equation are over the ground
field, while the base and the finite-fibre open are read geometrically. -/
theorem sixQuaternary_infiniteBase_normalizedFrame [CharZero k] {F : Poly k n} (H : NormalForms k 4 6)
    (model : H.hasModel F) (inf : H.geometricModel.base.Infinite) :
    ∃ (u : Fin 4 → Fin n) (v : Fin 6 → Fin n) (R : Matrix (Fin (6+4)) (Fin n) k) (N : NormalForms k 4 6),
      normalFramePivot R u v ∧ Function.Surjective R.mulVecLin ∧ F=normalFramePolynomial R N.outputs N.residual ∧
      N.geometricModel.base.Infinite ∧ N.geometricModel.genericallyFinite := by
  obtain ⟨u,v,R,N,pivot,sur,eq,T',D,J,out,_⟩ := sixQuaternary_normalizedFrameWithShear H model
  have gen := H.geometricModel.genericallyFinite_changeOutputCoordinates _ T' D out
    (sixQuaternary_infiniteBase_genericallyFinite H.geometricModel inf)
  refine ⟨u,v,R,N,pivot,sur,eq,?_,gen⟩
  · intro finite
    apply inf (N.geometricModel.finiteBase_changeCoordinates H.geometricModel T'.symm D.symm _ finite gen).1
    intro x
    rw [out,T'.apply_symm_apply,D.symm_apply_apply]

end DimensionGrowth
