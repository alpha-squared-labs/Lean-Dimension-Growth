/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointContainingBlockFrame
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticPlane

/-! Recovering the geometric scalar incidence on every original
quadratic slice in a block containing the free plane. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f h s t : ℕ}

private theorem scalarBlock_normalCovector {m : ℕ} (e : Vec k n ≃ₗ[k] (Vec k m × Vec k s))
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) m × Vec (Alg k) s))
    (over : ∀ z, R (extendVec (algebraMap k (Alg k)) z) =
      (extendVec (algebraMap k (Alg k)) (e z).1,extendVec (algebraMap k (Alg k)) (e z).2)) (l : Vec k n) :
    extendVec (algebraMap k (Alg k)) (normalCovector e l) = normalCovector R (extendVec (algebraMap k (Alg k)) l) := by
  let ι := algebraMap k (Alg k)
  funext i
  change ι (dot l (e.symm (Pi.single i 1,0))) = _
  rw [endpoint_extendDot]
  apply congrArg (dot (extendVec ι l))
  apply R.injective
  rw [over,e.apply_symm_apply,R.apply_symm_apply]
  ext j <;> simp [extendVec,Pi.single_apply,apply_ite]

/-- From a containing block and its original quadratic coefficients,
the free polynomial on each geometric fibre has precisely the
coefficient bH(t)+v of the original incidence. -/
theorem endpointContainingBlock_phase [Fintype k] (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k (f+h) × Vec k s))
    (R : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) (f+h) × Vec (Alg k) s))
    (O : Set (Vec k s)) (A : Vec k s → Mat k (f+h)) (D : Vec k s → Vec k (f+h)) (G : Vec k s → k) :
    let ι := algebraMap k (Alg k)
    (∀ z, R (extendVec ι z) = (extendVec ι (e z).1,extendVec ι (e z).2)) →
    (∀ a, (R (E.frame.symm (a,0))).2 = 0) →
    (∀ x ∈ O, ∀ w : Vec (Alg k) (f+h), R.symm (w,extendVec ι x) ∈ E.openSet) →
    (∀ x ∈ O, ∀ w : Vec (Alg k) (f+h), eval (R.symm (w,extendVec ι x)) (geometric E.F) =
      quad ((A x).map ι) w+dot (extendVec ι (D x)) w+ι (G x)) →
    ∀ (l : Vec k n),
      let V := normalCovector E.frame (extendVec ι l)
      ∃ J : Vec (Alg k) ((s+1)+h) ≃ₗ[Alg k] Vec (Alg k) (t+1),
        ∀ z ∈ quadraticScalarMask O, quadraticFreePhaseChart (quadraticScalarMatrix A z)
          (quadraticScalarLinear D (normalCovector e l) z)
          {y | J (Fin.append (extendVec ι z) y) ∈ singleEndpointIncidence E V} := by
  intro ι over inside opened models l V
  obtain ⟨j,N,free,normal⟩ := endpointContainingBlock_frame R E.frame inside
  let J := endpointContainingBlock_incidenceFrame N
  let vk := normalCovector e l
  have vfree (a : Vec (Alg k) f) : dot (extendVec ι vk) (j.symm (a,0)) = dot V a := by
    have main := endpoint_dualFrame R (extendVec ι l) (j.symm (a,0)) 0
    rw [free,endpoint_dualFrame] at main
    rw [show extendVec ι vk = _ from scalarBlock_normalCovector e R over l]
    simpa only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using main.symm
  refine ⟨J,?_⟩
  intro z active
  let x : Vec k s := front z
  let b := z (Fin.last s)
  let w' (a : Vec (Alg k) f) (y : Vec (Alg k) h) := j.symm (a,y)
  let ambient (w : Vec (Alg k) (f+h)) := R.symm (w,extendVec ι x)
  let y' (y : Vec (Alg k) h) := N (extendVec ι x,y)
  let values (y : Vec (Alg k) h) (i : Fin f) := eval (y' y) (E.H i)
  let coeff (y : Vec (Alg k) h) := ι b • values y + V
  let a' := (quadraticScalarMatrix A z).map ι
  let d' := extendVec ι (quadraticScalarLinear D vk z)
  let phase (w : Vec (Alg k) (f+h)) := quad a' w + dot d' w
  have hx : x ∈ O := active.2
  have nb : b ≠ 0 := active.1
  have matrix : a' = ι b • (A x).map ι := by ext i j; exact map_mul ι _ _
  have vector : d' = ι b • extendVec ι (D x) + extendVec ι vk := by
    funext i
    change ι (b*D x i+vk i) = ι b * ι (D x i) + ι (vk i)
    simp
  have rel (w) : phase w = ι b * eval (ambient w) (geometric E.F) + dot (extendVec ι vk) w - ι b*ι (G x) := by
    change quad a' w + dot d' w = _
    rw [matrix,vector,models x hx w]
    change w ⬝ᵥ ((ι b • (A x).map ι) *ᵥ w) + (ι b • extendVec ι (D x) + extendVec ι vk) ⬝ᵥ w = _
    rw [Matrix.smul_mulVec,dotProduct_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    change _ = ι b*(w ⬝ᵥ ((A x).map ι *ᵥ w) + extendVec ι (D x) ⬝ᵥ w+ι (G x)) + extendVec ι vk ⬝ᵥ w - _
    ring
  have split (a y) : w' a y = j.symm (a,0)+w' 0 y := by
    change j.symm (a,y) = j.symm (a,0)+j.symm (0,y)
    rw [←map_add]; simp
  have coordinate (a y) : E.frame (ambient (w' a y)) = (a,0)+E.frame (ambient (w' 0 y)) := by
    have eq : (w' a y,extendVec ι x) = (j.symm (a,0),0)+(w' 0 y,extendVec ι x) :=
      Prod.ext (split a y) (zero_add _).symm
    change E.frame (R.symm (w' a y,extendVec ι x)) = _
    rw [eq,map_add,free,map_add,E.frame.apply_symm_apply]
  have cubic (a y) : eval (ambient (w' a y)) (geometric E.F) =
      dot a (values y)+eval (ambient (w' 0 y)) (geometric E.F) := by
    rw [E.eqn,E.eqn,coordinate]
    change (a+(E.frame (ambient (w' 0 y))).1) ⬝ᵥ (fun i ↦ eval (0+(E.frame (ambient (w' 0 y))).2) (E.H i)) +
      eval (0+(E.frame (ambient (w' 0 y))).2) E.G = _
    have trans : (E.frame (ambient (w' 0 y))).2 = y' y := normal (extendVec ι x) y
    rw [zero_add,add_dotProduct,trans]
    exact add_assoc .. 
  refine ⟨j,coeff,fun y ↦ phase (w' 0 y),fun a y ↦ ?_,?_⟩
  · change phase (w' a y) = dot a (coeff y)+phase (w' 0 y)
    have freq : dot (extendVec ι vk) (w' a y) = dot V a + dot (extendVec ι vk) (w' 0 y) := by
      rw [split]
      exact (dotProduct_add ..).trans (congrArg (fun u ↦ u + dot (extendVec ι vk) (w' 0 y)) (vfree a))
    have dotc : dot a (coeff y) = ι b*dot a (values y)+dot V a := by
      change a ⬝ᵥ (ι b • values y+V) = _
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm a V]; rfl
    rw [rel,rel,cubic,freq,dotc]
    ring
  · ext y
    have coords := endpointContainingBlock_incidenceCoordinates N (extendVec ι z) y
    have normalValue : front (J (Fin.append (extendVec ι z) y)) = y' y := coords.1
    have scalar : J (Fin.append (extendVec ι z) y) (Fin.last t) = ι b := coords.2
    have openNormal : y' y ∈ E.normalOpen := by
      rw [show y' y = _ from (normal (extendVec ι x) y).symm]
      exact (E.open_eq _).1 (opened x hx _)
    change (_ ≠ 0 ∧ _ ∈ E.normalOpen ∧ ∀ i, _ = -V i) ↔ coeff y = 0
    rw [normalValue,scalar]
    simp only [map_ne_zero,openNormal,true_and]
    rw [and_iff_right nb,funext_iff]
    exact forall_congr' fun i ↦ (add_eq_zero_iff_eq_neg (a := ι b * values y i) (b := V i)).symm

end DimensionGrowth
