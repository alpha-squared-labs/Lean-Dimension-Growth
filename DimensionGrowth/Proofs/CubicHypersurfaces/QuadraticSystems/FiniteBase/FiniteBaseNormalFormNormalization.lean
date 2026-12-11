/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNormalFramePivots
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! Rational normalized chart representatives for the six quaternary outputs in the endpoint
incidence estimates for quadratic outputs. The shear is included in the new residual cubic. The
source and target isomorphisms of the output map extend to its geometric base and to the open of
finite fibres. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

structure NormalizedFiniteBaseSixFrame (F : Poly k n) where
  normalColumns : Fin 4 → Fin n
  tangentColumns : Fin 6 → Fin n
  matrix : Matrix (Fin (6+4)) (Fin n) k
  system : NormalForms k 4 6
  geometricSystem : NormalForms (Alg k) 4 6
  pivot : normalFramePivot matrix normalColumns tangentColumns
  onto : Function.Surjective matrix.mulVecLin
  equation : F=normalFramePolynomial matrix system.outputs system.residual
  outputs : ∀ i,geometricSystem.outputs i=geometric (system.outputs i)
  finiteBase : geometricSystem.base.Finite
  finiteGeneric : geometricSystem.genericallyFinite

theorem finiteBaseSix_normalizedFrame [Infinite k] {F : Poly k n} (frame : finiteBaseSixResidueFrame F) :
    Nonempty (NormalizedFiniteBaseSixFrame F) := by
  obtain ⟨A,H,M,onto,eq,outputs,base,gen⟩ := frame
  obtain ⟨u,v,R,S,B,T,su,tu,sur,pivot,blocks⟩ := normalFramePivots_exist A onto
  obtain ⟨N,ground,_,phase⟩ := H.changeBlocks S B T su tu
  let φ := algebraMap k (Alg k)
  let U := S.map φ
  let V := T.map φ
  have unit {r : ℕ} (W : Mat k r) (h : IsUnit W.det) : IsUnit (W.map φ).det := by
    exact (show φ W.det=(W.map φ).det from φ.map_det W) ▸ h.map φ
  obtain ⟨E,geom,vals,_⟩ := M.changeBlocks U (B.map φ) V (unit S su) (unit T tu)
  have eqOutputs (i) : E.outputs i=geometric (N.outputs i) := by
    change E.outputs i=map φ (N.outputs i)
    rw [geom,ground,NormalForms.changedOutput_map]
    exact congrArg (fun Q ↦ NormalForms.changedOutput U V Q i) (funext outputs)
  have iso {d : ℕ} (P : Mat (Alg k) d) (h : IsUnit P.det) : Function.Bijective P.mulVecLin :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h),
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h)⟩
  let T' := LinearEquiv.ofBijective V.mulVecLin (iso V (unit T tu))
  let D := LinearEquiv.ofBijective Uᵀ.mulVecLin (iso Uᵀ (U.isUnit_det_transpose (unit S su)))
  obtain ⟨finite,generic⟩ := M.finiteBase_changeCoordinates E T' D vals base gen
  refine ⟨u,v,R,N,E,pivot,sur,?_,eqOutputs,finite,generic⟩
  apply MvPolynomial.funext
  intro z
  rw [eq,normalFramePolynomial_eval,normalFramePolynomial_eval,(blocks z).1,(blocks z).2]
  exact phase _ _

end DimensionGrowth
