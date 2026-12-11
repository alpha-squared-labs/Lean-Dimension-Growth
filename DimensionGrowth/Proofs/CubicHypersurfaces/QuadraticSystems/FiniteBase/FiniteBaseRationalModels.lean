/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseResidueFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The rational presentation from the endpoint incidence estimates for quadratic outputs as a
rectangular polynomial certificate and its behaviour under scaling the original equation. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

theorem finiteBaseSixResidueFrame_iff [Infinite k] :
    finiteBaseSixResidueFrame F ↔ ∃ H : NormalForms k 4 6, H.hasModel F ∧
      ∃ M : NormalForms (Alg k) 4 6, (∀ i,M.outputs i=geometric (H.outputs i)) ∧ M.base.Finite ∧ M.genericallyFinite := by
  let E := splitEndpointCoordinates k 6 4
  constructor
  · rintro ⟨A,H,M,sur,eq,outputs,base,gen⟩
    refine ⟨H,⟨E.toLinearMap.comp A.mulVecLin,E.surjective.comp sur,fun x ↦ ?_⟩,M,outputs,base,gen⟩
    rw [eq,normalFramePolynomial_eval]
    rfl
  · rintro ⟨H,⟨L,sur,values⟩,M,outputs,base,gen⟩
    let T := E.symm.toLinearMap.comp L
    have same (x) : E (T.toMatrix' *ᵥ x)=L x := by rw [T.toMatrix'_mulVec];exact E.apply_symm_apply _
    refine ⟨T.toMatrix',H,M,?_,?_,outputs,base,gen⟩
    · intro y
      obtain ⟨x,hx⟩ := (E.symm.surjective.comp sur) y
      exact ⟨x,(T.toMatrix'_mulVec x).trans hx⟩
    · apply MvPolynomial.funext
      intro x
      rw [normalFramePolynomial_eval]
      rw [show front (n:=4) (T.toMatrix' *ᵥ x)=(L x).1 from congrArg Prod.fst (same x),
        show back (m:=6) (T.toMatrix' *ᵥ x)=(L x).2 from congrArg Prod.snd (same x)]
      exact values x

theorem finiteBaseSixResidueFrame_scale [Infinite k] {a : k} (na : a≠0) (frame : finiteBaseSixResidueFrame F) :
    finiteBaseSixResidueFrame (a • F) := by
  obtain ⟨H,⟨L,sur,values⟩,M,outputs,base,gen⟩ := finiteBaseSixResidueFrame_iff.mp frame
  have cubic : (a • H.residual).IsHomogeneous 3 := by
    change a • H.residual∈homogeneousSubmodule (Fin 4) k 3
    exact (homogeneousSubmodule (Fin 4) k 3).smul_mem a H.cubic
  let N : NormalForms k 4 6 := {H with residual:=a • H.residual,cubic:=cubic}
  let L' := (a • (LinearMap.fst k (Vec k 6) (Vec k 4))).prod (LinearMap.snd k (Vec k 6) (Vec k 4))
  apply finiteBaseSixResidueFrame_iff.mpr
  refine ⟨N,⟨L'.comp L,?_,fun x ↦ ?_⟩,M,outputs,base,gen⟩
  · rintro ⟨v,x⟩
    obtain ⟨z,hz⟩ := sur (a⁻¹ • v,x)
    refine ⟨z,?_⟩
    change L' (L z)=(v,x)
    rw [hz]
    exact Prod.ext (smul_inv_smul₀ na v) rfl
  · change eval x (a • F)=dot (a • (L x).1) (H.mapValue (L x).2)+eval (L x).2 (a • H.residual)
    simp only [smul_eq_C_mul,map_mul,eval_C,values,mul_add]
    rw [show dot (a • (L x).1) (H.mapValue (L x).2)=a*dot (L x).1 (H.mapValue (L x).2) from smul_dotProduct ..]

theorem finiteBaseSixResidueFrame_ne_zero (frame : finiteBaseSixResidueFrame F) : F≠0 := by
  intro zero
  obtain ⟨A,H,M,sur,eq,outputs,_,_⟩ := frame
  let φ := algebraMap k (Alg k)
  let P := (A.map φ).mulVecLin
  have onto : Function.Surjective P := by simpa only [Matrix.toMatrix'_mulVecLin] using geometricQuotient_surjective A.mulVecLin sur
  have van : normalFramePolynomial (A.map φ) (fun i ↦ map φ (H.outputs i)) (map φ H.residual)=0 := by
    rw [←normalFramePolynomial_map,←eq,zero,map_zero]
  have value (u : Vec (Alg k) 6) (x : Vec (Alg k) 4) :
      dot u (M.mapValue x)+eval x (map φ H.residual)=0 := by
    obtain ⟨z,hz⟩ := onto (Fin.append u x)
    have test := congrArg (eval z) van
    rw [normalFramePolynomial_eval,map_zero,show A.map φ *ᵥ z=Fin.append u x from hz,
      show front (Fin.append u x)=u from funext (Fin.append_left u x),
      show back (Fin.append u x)=x from funext (Fin.append_right u x)] at test
    have vals : M.mapValue x=fun i ↦ eval x (map φ (H.outputs i)) := funext fun i ↦ congrArg (eval x) (outputs i)
    rw [vals]
    exact test
  apply M.independent.ne_zero 0
  apply MvPolynomial.funext
  intro x
  have residual := value 0 x
  have out := value (Pi.single 0 1) x
  change (0 : Vec (Alg k) 6) ⬝ᵥ M.mapValue x+_=0 at residual
  change Pi.single 0 1 ⬝ᵥ M.mapValue x+_=0 at out
  rw [zero_dotProduct,zero_add] at residual
  rw [map_zero]
  change M.mapValue x 0=0
  simpa only [single_one_dotProduct,residual,add_zero] using out

end DimensionGrowth
