/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Descent of a single endpoint to the residue-field adapted frame.
The coefficients and the equations for its geometric mask are not
required in the ground field. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def endpointFrameOver (E : Endpoint k n f t) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) : Prop :=
  ∀ z, E.frame (extendVec (algebraMap k (Alg k)) z) =
    (extendVec (algebraMap k (Alg k)) (e z).1,extendVec (algebraMap k (Alg k)) (e z).2)

theorem endpoint_extendDot {s : ℕ} (x y : Vec k s) :
    algebraMap k (Alg k) (dot x y) =
      dot (extendVec (algebraMap k (Alg k)) x) (extendVec (algebraMap k (Alg k)) y) := by
  simp [dot,extendVec]

theorem rationalEndpointFrame_values (E : Endpoint k n f t) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (over : endpointFrameOver E e) :
    ∃ (H : Vec k t → Vec k f) (G : Vec k t → k),
      (∀ x i, algebraMap k (Alg k) (H x i) = eval (extendVec (algebraMap k (Alg k)) x) (E.H i)) ∧
      (∀ a x, eval (e.symm (a,x)) E.F = dot a (H x) + G x) := by
  let ι := algebraMap k (Alg k)
  let F (a : Vec k f) (x : Vec k t) := eval (e.symm (a,x)) E.F
  let G (x) := F 0 x
  let H (x) (i : Fin f) := F (Pi.single i 1) x-G x
  have raw (a : Vec k f) (x : Vec k t) : ι (F a x) =
      dot (extendVec ι a) (fun i ↦ eval (extendVec ι x) (E.H i)) + eval (extendVec ι x) E.G := by
    calc
      _ = eval (extendVec ι (e.symm (a,x))) (geometric E.F) := MvPolynomial.map_eval .. 
      _ = _ := by rw [E.eqn,over,e.apply_symm_apply]
  have zero : extendVec ι (0 : Vec k f) = 0 := by ext i; simp [extendVec]
  have pzero (x) : ι (G x) = eval (extendVec ι x) E.G := by
    simpa [G,zero,dot] using raw 0 x
  have coeff (x) (i : Fin f) : ι (H x i) = eval (extendVec ι x) (E.H i) := by
    simp only [H,map_sub,raw,pzero,add_sub_cancel_right]
    have axis : extendVec ι (Pi.single i (1:k)) = Pi.single i 1 := by
      funext j; simp [extendVec,Pi.single_apply,apply_ite]
    rw [axis]
    exact single_one_dotProduct .. 
  refine ⟨H,G,coeff,fun a x ↦ ι.injective ?_⟩
  rw [show eval (e.symm (a,x)) E.F = F a x from rfl,raw,map_add,endpoint_extendDot,pzero]
  congr 2
  funext i
  exact (coeff x i).symm

theorem rationalEndpointFrame_frequency (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e) (l : Vec k n) :
    extendVec (algebraMap k (Alg k)) (normalCovector e l) =
      normalCovector E.frame (extendVec (algebraMap k (Alg k)) l) := by
  let ι := algebraMap k (Alg k)
  funext i
  change ι (dot l (e.symm (Pi.single i 1,0))) = _
  rw [endpoint_extendDot]
  apply congrArg (dot (extendVec ι l))
  apply E.frame.injective
  rw [over,e.apply_symm_apply,E.frame.apply_symm_apply]
  ext j <;> simp [extendVec,Pi.single_apply,apply_ite]

/-- Removing the dummy second scalar from the original transform
retains the factor 1/Q, with no choice of adapted coordinates. -/
theorem singleEndpoint_original_normalization [Fintype k] [DecidableEq k] (E : Endpoint k n f t)
    (ψ : AddChar k ℂ) (l : Vec k n) : E.original ψ 0 l false = (Fintype.card k : ℂ)⁻¹ *
      ∑ b : k, (if b ≠ 0 then phaseSum ψ {x | geomGrid E.openSet x}
        (fun x ↦ b*eval x E.F + dot l x) else 0) := by
  classical
  simp only [Endpoint.original,Bool.false_eq_true,ite_false,false_implies,and_true,zpow_neg_one]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b = 0 <;> simp [scalars,hb,geomGrid]

end DimensionGrowth
