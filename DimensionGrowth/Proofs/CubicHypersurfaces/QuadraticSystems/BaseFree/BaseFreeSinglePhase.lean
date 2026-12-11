/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricCard
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrames
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! A single nonzero scalar specifies one affine quadratic level after
orthogonality in the free plane. The bound counts its distinct geometric
points and applies to every original linear frequency. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem baseFree_singlePhase {k : Type} [Field k] [Fintype k] {f t : ℕ}
    {F : Poly k (f+t)} (geom : geomNormal F t f (fun M ↦ M.base=∅))
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (b : k) (nonzero : b≠0) (l : Vec k (f+t)) :
    ‖∑ x : Vec k (f+t), ψ (b*eval x F+dot l x)‖ ≤ (2:ℝ)^t * residueSize k^f := by
  classical
  let φ := algebraMap k (Alg k)
  obtain ⟨e,J,M,H,G,free,_,values,output,form⟩ := NormalForms.baseFree_rationalFrame geom
  let E : Endpoint k (f+t) f t :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  let v := normalCovector e l
  let w := tangentCovector e l
  let target : Vec k f := b⁻¹ • (-v)
  let S := {x : Vec k t | b • H x+v=0}
  have incl : Set.MapsTo (extendVec φ) S (M.fiber (extendVec φ target)) := by
    intro x hx
    change M.mapValue (extendVec φ x)=extendVec φ target
    rw [←output]
    apply congrArg (extendVec φ)
    have eq : b • H x= -v := add_eq_zero_iff_eq_neg.mp hx
    dsimp only [target]
    rw [←eq,smul_smul,inv_mul_cancel₀ nonzero,one_smul]
  have inj : Function.Injective (extendVec φ (n:=t)) := fun _ _ eq ↦ funext fun i ↦ φ.injective (congrFun eq i)
  have size := (Set.ncard_le_ncard_of_injOn _ incl inj.injOn (M.baseFree_fibre_finite free _)).trans
    (M.baseFree_fibre_card free _)
  have card : (S.ncard:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast size
  have slice : endpointScalarNormalSlice ψ Set.univ H G v w b = phaseSum ψ S (fun x ↦ b*G x+dot w x) := by
    simp only [endpointScalarNormalSlice,phaseSum,Set.mem_univ,true_and,S,Set.mem_ofPred_eq]
  have formula := rationalDirections_sliceOrthogonality E e Set.univ (fun _ _ ↦ Iff.rfl) H G form ψ nontriv l b
  have raw : (∑ x : Vec k (f+t), ψ (b*eval x F+dot l x)) =
      (Fintype.card k:ℂ)^f * endpointScalarNormalSlice ψ Set.univ H G v w b := by
    simpa only [phaseSum,show {x | geomGrid E.openSet x}=Set.univ from rfl,Set.mem_univ,ite_true] using formula
  rw [raw,slice,norm_mul,norm_pow,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right ((endpointPhaseSum_le_card ..).trans card) (by positivity)

/-- The centered indicator has the same bound after averaging over its
nonzero scalars. This includes the zero linear frequency. -/
theorem baseFree_centeredFT {k : Type} [Field k] [Fintype k] {f t : ℕ}
    {F : Poly k (f+t)} (geom : geomNormal F t f (fun M ↦ M.base=∅))
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (l : Vec k (f+t)) :
    ‖singleFT ψ (centered F Set.univ) l‖ ≤ (2:ℝ)^t * residueSize k^f := by
  apply centeredFT_of_phase_bounds ψ nontriv F l _ (by dsimp [residueSize]; positivity)
  exact fun b hb ↦ baseFree_singlePhase geom ψ nontriv b hb l

end DimensionGrowth
