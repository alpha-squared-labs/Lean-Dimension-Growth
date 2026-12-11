/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Ground-field orthogonality for a free plane defined over the
original field, with arbitrary geometric adapted coordinates. The
incidence is pulled back before taking its ground-field grid. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {f t : ℕ}

private def normalScalarChange (T : Vec k t ≃ₗ[k] Vec k t) : Vec k (t+1) ≃ₗ[k] Vec k (t+1) :=
  let s := splitEndpointCoordinates k t 1
  (s.trans (T.prodCongr (LinearEquiv.refl k _))).trans s.symm

private theorem normalScalarChange_front (T : Vec k t ≃ₗ[k] Vec k t) (z : Vec k (t+1)) :
    front (normalScalarChange T z) = T (front z) := funext fun _ ↦ Fin.append_left ..

private theorem normalScalarChange_last (T : Vec k t ≃ₗ[k] Vec k t) (z : Vec k (t+1)) :
    normalScalarChange T z (Fin.last t) = z (Fin.last t) := Fin.append_right (i := (0:Fin 1)) ..

/-- The exact incidence for the residual ground-field sum is the pullback
under an invertible geometric change in the transverse coordinates. -/
theorem rationalEndpointPlane_orthogonality [Fintype k] [DecidableEq k] (E : Endpoint k (f+t) f t)
    (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (dirs : rationalEndpointDirections E e)
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (l : Vec k (f+t)) :
    let V := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    ∃ (J : Vec (Alg k) (t+1) ≃ₗ[Alg k] Vec (Alg k) (t+1)) (g : Vec k (t+1) → k),
      E.original ψ 0 l false = ((Fintype.card k:ℂ)^f/(Fintype.card k:ℂ)) *
        phaseSum ψ {z | geomGrid (J ⁻¹' singleEndpointIncidence E V) z} g := by
  classical
  intro V
  let ι := algebraMap k (Alg k)
  obtain ⟨A,T,free,quotient⟩ := fullRationalEndpointBlocks E e dirs
  obtain ⟨O,H,G,mask,form,coeff⟩ := rationalEndpointDirections_model E e dirs
  let J := normalScalarChange T
  let P := ((dotProductEquiv (Alg k) (Fin f)).trans A.dualMap).trans (dotProductEquiv (Alg k) (Fin f)).symm
  let v := normalCovector e l
  let w := tangentCovector e l
  let values (x : Vec k t) (i : Fin f) := eval (T (extendVec ι x)) (E.H i)
  have ea (i : Fin f) : extendVec ι (Pi.single i (1:k)) = Pi.single i 1 := by
    funext j; simp [extendVec,Pi.single_apply,apply_ite]
  have pv (h : Vec (Alg k) f) (i : Fin f) : P h i = dot h (A (Pi.single i 1)) := rfl
  have hz (x : Vec k t) : extendVec ι (H x) = P (values x) := by
    funext i
    rw [pv]
    have h := coeff x i
    simp only [free,quotient] at h
    change ι (H x i) = dot (A (extendVec ι (Pi.single i (1:k)))) (values x) at h
    rw [ea] at h
    exact h.trans (dotProduct_comm ..)
  have hv : extendVec ι v = P V := by
    funext i
    rw [pv]
    change ι (dot l (e.symm (Pi.single i 1,0))) = _
    rw [endpoint_extendDot]
    have h := endpoint_dualFrame E.frame (extendVec ι l) (A (extendVec ι (Pi.single i (1:k)))) 0
    rw [←free _,E.frame.symm_apply_apply,ea] at h
    simpa only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using h
  have eqv (x : Vec k t) (b : k) : b • H x + v = 0 ↔ ι b • values x + V = 0 := by
    have emb (y : Vec k f) : extendVec ι y = 0 ↔ y = 0 := by
      constructor
      · intro h
        funext i
        exact (map_eq_zero ι).mp (congrFun h i)
      · rintro rfl
        ext; simp [extendVec]
    have mapped : extendVec ι (b • H x + v) = P (ι b • values x + V) := by
      rw [map_add,map_smul,←hz,←hv]
      funext i
      change ι (b * H x i + v i) = ι b * ι (H x i) + ι (v i)
      simp
    rw [←emb,mapped,P.map_eq_zero_iff]
  have om (x : Vec k t) : x ∈ O ↔ T (extendVec ι x) ∈ E.normalOpen := by
    rw [←mask 0 x,geomGrid,E.open_eq]
    change (E.frame (extendVec ι (e.symm (0,x)))).2 ∈ _ ↔ _
    rw [quotient]
  let Y := {z : Vec k (t+1) | geomGrid (J ⁻¹' singleEndpointIncidence E V) z}
  let g (z : Vec k (t+1)) := z (Fin.last t)*G (front z)+dot w (front z)
  have head (x : Vec k t) (b : k) : front (Fin.snoc x b : Vec k (t+1)) = x := by
    funext i; exact Fin.snoc_castSucc .. 
  have test (x : Vec k t) (b : k) : Fin.snoc x b ∈ Y ↔ b ≠ 0 ∧ x ∈ O ∧ b • H x + v = 0 := by
    let z : Vec k (t+1) := Fin.snoc x b
    have gz : front (extendVec ι z) = extendVec ι x := congrArg (extendVec ι) (head x b)
    have zl : (extendVec ι z) (Fin.last t) = ι b := congrArg ι (Fin.snoc_last ..)
    change J (extendVec ι z) (Fin.last t) ≠ 0 ∧
      front (J (extendVec ι z)) ∈ E.normalOpen ∧
      (∀ i, J (extendVec ι z) (Fin.last t)*eval (front (J (extendVec ι z))) (E.H i) = -V i) ↔ _
    rw [show J = normalScalarChange T from rfl,normalScalarChange_front,normalScalarChange_last,gz,zl,
      map_ne_zero,←om,eqv]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [funext_iff]
    exact forall_congr' (fun i ↦ (add_eq_zero_iff_eq_neg (a := ι b*values x i) (b := V i)).symm)
  refine ⟨J,g,?_⟩
  rw [rationalDirections_originalFormula E e O H G mask form ψ hψ l]
  apply congrArg (fun z : ℂ ↦ ((Fintype.card k:ℂ)^f/(Fintype.card k:ℂ))*z)
  change _ = phaseSum ψ Y g
  unfold phaseSum
  rw [← (Fin.snocEquiv (fun _ : Fin (t+1) ↦ k)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  change (if b ≠ 0 then _ else 0) = ∑ x : Vec k t, if Fin.snoc x b ∈ Y then ψ (g (Fin.snoc x b)) else 0
  have phase (x : Vec k t) : g (Fin.snoc x b) = b*G x + dot w x := by simp only [g,head,Fin.snoc_last]
  simp_rw [test,phase]
  by_cases nb : b = 0
  · simp [nb]
  · simp only [nb,ne_eq,not_false_eq_true,ite_true,true_and,endpointScalarNormalSlice]
    apply Finset.sum_congr rfl
    intro x _
    by_cases active : x ∈ O ∧ b • H x + v = 0 <;> simp only [v,w] at active ⊢ <;> simp [active]

end DimensionGrowth
