/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittTransfer
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryGauss

/-! The full original binary trace has size O(q⁷) for every set of five
independent ternary polars, uniformly in the residual and the Witt class. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixOutputConjugate

theorem trace_uniform : ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k),
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),
      ‖trace M ψ p l v d h w‖≤C*residueSize k^7 := by
  obtain ⟨b,fam⟩ := twoEndpointFamily_complexity 3 5
  obtain ⟨C,count⟩ := finiteFieldConstructible_count b (3+2)
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ M ψ nt p l v d h w
  let φ := algebraMap k (Alg k)
  let N := M.ternary.geometricModel
  let X := twoEndpointFiber N (extendVec φ p) (extendVec φ v)
  let S := twoEndpointFiber M.ternary p v
  let u := Fin.append (extendVec φ p) (extendVec φ v)
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg _
  have cx : complexity X b := by
    have generic := (fam _ N).fibre u
    change complexity {x | Fin.append u x∈twoEndpointFamily N} b at generic
    convert generic using 1
    ext x
    change x∈twoEndpointFiber N _ _ ↔ back (Fin.append u x)∈twoEndpointFiber N (front (front (Fin.append u x))) (back (front (Fin.append u x)))
    rw [show front (Fin.append u x)=u from funext (Fin.append_left u x),show back (Fin.append u x)=x from funext (Fin.append_right u x),
      show front u=extendVec φ p from funext (Fin.append_left _ _),show back u=extendVec φ v from funext (Fin.append_right _ _)]
  have card : (S.ncard:ℝ)≤C*q^2 := by
    rw [show S={z | geomGrid X z} from M.geometricFibre p v]
    exact (count k X 2 cx (fiveTernary_twoEndpoint_dimension N (by decide) _ _)).2
  have each (z : Vec k 5) : ‖M.slice ψ d h w p l z‖≤q^2 := by
    unfold SixPolarBinaryModel.slice
    apply (norm_sum_le ..).trans
    simp [AddChar.norm_apply,q,residueSize]
  rw [trace,←M.coreTrace_split ψ nt,norm_mul,norm_pow,Complex.norm_natCast]
  have sum : ‖∑ z∈(Set.toFinite S).toFinset,M.slice ψ d h w p l z‖≤S.ncard*q^2 := by
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum fun z _ ↦ each z).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card S]
  apply (mul_le_mul_of_nonneg_left sum (pow_nonneg qp 3)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card (pow_nonneg qp 2)) (pow_nonneg qp 3)).trans
  calc q^3*(C*q^2*q^2)=C*q^7 := by ring
       _≤_ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp 7)

end DimensionGrowth.SixOutputConjugate
