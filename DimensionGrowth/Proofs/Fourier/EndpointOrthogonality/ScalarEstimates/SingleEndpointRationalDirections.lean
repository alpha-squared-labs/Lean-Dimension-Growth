/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointOrthogonality
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Orthogonality in every subspace of the geometric free directions
that is available over the residue field. The geometric coordinate
frame away from those directions can be arbitrary. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t a m : ℕ}

/-- The rational span selected by e is carried into the geometric free
subspace. A basis of the entire geometric frame need not descend. -/
def rationalEndpointDirections (E : Endpoint k n f t) (e : Vec k n ≃ₗ[k] (Vec k a × Vec k m)) : Prop :=
  ∀ y, (E.frame (extendVec (algebraMap k (Alg k)) (e.symm (y,0)))).2 = 0

theorem rationalEndpointDirections_model (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k a × Vec k m)) (dirs : rationalEndpointDirections E e) :
    let ι := algebraMap k (Alg k)
    let coord (y : Vec k a) (x : Vec k m) := E.frame (extendVec ι (e.symm (y,x)))
    ∃ (O : Set (Vec k m)) (H : Vec k m → Vec k a) (G : Vec k m → k),
      (∀ y x, geomGrid E.openSet (e.symm (y,x)) ↔ x ∈ O) ∧
      (∀ y x, eval (e.symm (y,x)) E.F = dot y (H x)+G x) ∧
      ∀ x i, ι (H x i) = dot (coord (Pi.single i 1) 0).1 (fun j ↦ eval (coord 0 x).2 (E.H j)) := by
  classical
  intro ι coord
  let emb : Vec k n →ₗ[k] Vec (Alg k) n := LinearMap.pi fun i ↦
    (Algebra.linearMap k (Alg k)).comp (LinearMap.proj i)
  let J := ((E.frame.toLinearMap.restrictScalars k).comp emb).comp e.symm.toLinearMap
  have split (y : Vec k a) (x : Vec k m) : coord y x = coord y 0+coord 0 x := by
    change J (y,x) = J (y,0)+J (0,x)
    rw [←map_add]
    simp
  have normal (y : Vec k a) (x : Vec k m) : (coord y x).2 = (coord 0 x).2 := by
    rw [split]
    change (coord y 0).2+(coord 0 x).2 = _
    rw [show (coord y 0).2 = 0 from dirs y,zero_add]
  let F (y : Vec k a) (x : Vec k m) := eval (e.symm (y,x)) E.F
  let O := {x | (coord 0 x).2 ∈ E.normalOpen}
  let G (x) := F 0 x
  let H (x) (i : Fin a) := F (Pi.single i 1) x-G x
  let values (x : Vec k m) (i : Fin f) := eval (coord 0 x).2 (E.H i)
  let V := (LinearMap.fst k (Vec (Alg k) f) (Vec (Alg k) t)).comp (J.comp (LinearMap.inl k _ _))
  let D (x : Vec k m) := ((dotProductEquiv (Alg k) (Fin f) (values x)).restrictScalars k).comp V
  have raw (y : Vec k a) (x : Vec k m) : ι (F y x) =
      dot (coord y x).1 (values x)+eval (coord 0 x).2 E.G := by
    rw [show ι (F y x) = eval (extendVec ι (e.symm (y,x))) (geometric E.F) from MvPolynomial.map_eval ..,E.eqn]
    change dot (coord y x).1 (fun i ↦ eval (coord y x).2 (E.H i))+eval (coord y x).2 E.G = _
    rw [normal]
  have splitValue (y) (x) : ι (F y x) = D x y + ι (G x) := by
    rw [raw,show G x = F 0 x from rfl,raw,split y x]
    change ((coord y 0).1+(coord 0 x).1) ⬝ᵥ values x +_ = values x ⬝ᵥ (coord y 0).1 + (_+_)
    rw [add_dotProduct,dotProduct_comm (values x) (coord y 0).1,add_assoc]
    rfl
  have coeff (x) (i) : ι (H x i) = D x (Pi.single i 1) := by
    change ι (F (Pi.single i 1) x-G x) = _
    rw [map_sub,splitValue,add_sub_cancel_right]
  refine ⟨O,H,G,fun y x ↦ ?_,fun y x ↦ ?_,fun x i ↦ (coeff x i).trans ?_⟩
  · rw [geomGrid,E.open_eq]
    change (coord y x).2 ∈ _ ↔ _
    rw [normal]
    rfl
  · apply ι.injective
    change ι (F y x) = _
    rw [splitValue,map_add]
    congr 1
    have axis (i : Fin a) : (fun j : Fin a ↦ if i = j then (1:k) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply,eq_comm]
    rw [LinearMap.pi_apply_eq_sum_univ (D x)]
    simp only [axis,Algebra.smul_def,dot,map_sum,map_mul,coeff]
    rfl
  · change values x ⬝ᵥ (coord (Pi.single i 1) 0).1 = (coord (Pi.single i 1) 0).1 ⬝ᵥ values x
    exact dotProduct_comm .. 

theorem rationalDirections_originalFormula [Fintype k] [DecidableEq k] (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k a × Vec k m)) (O : Set (Vec k m)) (H : Vec k m → Vec k a)
    (G : Vec k m → k) (mask : ∀ y x, geomGrid E.openSet (e.symm (y,x)) ↔ x ∈ O)
    (form : ∀ y x, eval (e.symm (y,x)) E.F = dot y (H x)+G x) (ψ : AddChar k ℂ)
    (hψ : ψ ≠ 1) (l : Vec k n) : E.original ψ 0 l false =
        ((Fintype.card k:ℂ)^a/(Fintype.card k:ℂ)) *
        ∑ b : k, if b ≠ 0 then endpointScalarNormalSlice ψ O H G (normalCovector e l) (tangentCovector e l) b else 0 := by
  classical
  rw [singleEndpoint_original_normalization,div_eq_inv_mul,mul_assoc]
  apply congrArg (fun c : ℂ ↦ (Fintype.card k:ℂ)⁻¹*c)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b = 0
  · simp [hb]
  · simpa [hb] using rationalDirections_sliceOrthogonality E e O mask H G form ψ hψ l b

/-- Every ground-field free direction is removed exactly. If a of the f
geometric free coordinates descend, the original scalar normalization
leaves Q^a/Q; the other coordinates and every nonzero scalar are retained. -/
theorem singleEndpoint_rationalDirections [Fintype k] [DecidableEq k] (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k a × Vec k m)) (dirs : rationalEndpointDirections E e) :
    ∃ (O : Set (Vec k m)) (H : Vec k m → Vec k a) (G : Vec k m → k),
      (∀ y x, geomGrid E.openSet (e.symm (y,x)) ↔ x ∈ O) ∧
      (∀ y x, eval (e.symm (y,x)) E.F = dot y (H x)+G x) ∧
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ l, E.original ψ 0 l false =
        ((Fintype.card k:ℂ)^a/(Fintype.card k:ℂ)) *
        ∑ b : k, if b ≠ 0 then endpointScalarNormalSlice ψ O H G (normalCovector e l) (tangentCovector e l) b else 0 := by
  obtain ⟨O,H,G,mask,form,_⟩ := rationalEndpointDirections_model E e dirs
  exact ⟨O,H,G,mask,form,rationalDirections_originalFormula E e O H G mask form⟩

end DimensionGrowth
