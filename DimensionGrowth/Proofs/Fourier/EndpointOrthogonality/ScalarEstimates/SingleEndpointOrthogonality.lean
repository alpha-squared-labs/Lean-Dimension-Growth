/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointFrame

/-! Exact normal-direction orthogonality in residue-field adapted
coordinates. Summation removes the free coordinates; the original
single nonzero scalar has normalization 1/Q. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}

def endpointScalarNormalSlice (ψ : AddChar k ℂ) (O : Set (Vec k t)) (H : Vec k t → Vec k f)
    (G : Vec k t → k) (v : Vec k f) (w : Vec k t) (b : k) : ℂ := by
  classical
  exact ∑ x : Vec k t, if x ∈ O ∧ b • H x + v = 0 then ψ (b*G x + dot w x) else 0

theorem rationalDirections_sliceOrthogonality {s u : ℕ} (E : Endpoint k n s u) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (O : Set (Vec k t)) (domain : ∀ a x, geomGrid E.openSet (e.symm (a,x)) ↔ x ∈ O)
    (H : Vec k t → Vec k f) (G : Vec k t → k)
    (form : ∀ a x, eval (e.symm (a,x)) E.F = dot a (H x)+G x) (ψ : AddChar k ℂ)
    (hψ : ψ ≠ 1) (l : Vec k n) (b : k) :
    phaseSum ψ {x | geomGrid E.openSet x} (fun x ↦ b*eval x E.F+dot l x) =
      (Fintype.card k:ℂ)^f * endpointScalarNormalSlice ψ O H G
        (normalCovector e l) (tangentCovector e l) b := by
  classical
  let v := normalCovector e l
  let w := tangentCovector e l
  have term (a) (x) : b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x)) =
      dot (b • H x+v) a+(b*G x+dot w x) := by
    have coeff : dot (b • H x+v) a = b*dot a (H x)+dot v a := by
      change _ ⬝ᵥ a = b*(a ⬝ᵥ H x) + v ⬝ᵥ a
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (H x) a]
    rw [form,endpoint_dualFrame,coeff]
    dsimp only [v,w]
    ring
  unfold phaseSum endpointScalarNormalSlice
  rw [← e.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ a : Vec k f, if geomGrid E.openSet (e.symm (a,x))
    then ψ (b*eval (e.symm (a,x)) E.F+dot l (e.symm (a,x))) else 0) =
    (Fintype.card k:ℂ)^f * (if x ∈ O ∧ b • H x+v = 0 then ψ (b*G x+dot w x) else 0)
  simp only [domain,term,AddChar.map_add_eq_mul]
  by_cases mask : x ∈ O
  · simp only [mask,true_and,ite_true]
    rw [←Finset.sum_mul,sum_char_dot ψ hψ]
    by_cases yes : b • H x+v = 0 <;> simp [yes,w]
  · simp [mask]

/-- The normalized original one-scalar transform is exactly Q^f/Q times
a sum on the rational points of the *geometric* scalar-centre fibre. -/
theorem rationalEndpointFrame_orthogonality (E : Endpoint k n f t)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (over : endpointFrameOver E e)
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (l : Vec k n) :
    let ι := algebraMap k (Alg k)
    let V := normalCovector E.frame (extendVec ι l)
    ∃ g : Vec k (t+1) → k, E.original ψ 0 l false =
      ((Fintype.card k:ℂ)^f/(Fintype.card k:ℂ)) *
        phaseSum ψ {z | geomGrid (singleEndpointIncidence E V) z} g := by
  classical
  intro ι V
  obtain ⟨H,G,output,form⟩ := rationalEndpointFrame_values E e over
  let v := normalCovector e l
  let w := tangentCovector e l
  let O := {x | geomGrid E.normalOpen x}
  let T := {z : Vec k (t+1) | geomGrid (singleEndpointIncidence E V) z}
  let g (z : Vec k (t+1)) := z (Fin.last t)*G (front z)+dot w (front z)
  have freq : extendVec ι v = V := rationalEndpointFrame_frequency E e over l
  have head (x : Vec k t) (b : k) : front (Fin.snoc x b) = x := by
    funext i
    change (Fin.snoc (α := fun _ : Fin (t+1) ↦ k) x b) i.castSucc = x i
    simp
  have test (x : Vec k t) (b : k) : Fin.snoc x b ∈ T ↔ b ≠ 0 ∧ x ∈ O ∧ b • H x+v = 0 := by
    change ι ((Fin.snoc x b : Vec k (t+1)) (Fin.last t)) ≠ 0 ∧
      extendVec ι (front (Fin.snoc x b : Vec k (t+1))) ∈ E.normalOpen ∧
      (∀ i, ι ((Fin.snoc x b : Vec k (t+1)) (Fin.last t))*eval (extendVec ι (front (Fin.snoc x b : Vec k (t+1)))) (E.H i) = -V i) ↔ _
    rw [head,Fin.snoc_last,map_ne_zero]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [funext_iff]
    apply forall_congr'
    intro i
    change _ ↔ b*H x i + v i = 0
    rw [← output x i,← freq]
    change ι b*ι (H x i) = -ι (v i) ↔ _
    rw [← map_mul,← map_neg,ι.injective.eq_iff,add_eq_zero_iff_eq_neg]
  have phase (x : Vec k t) (b : k) : g (Fin.snoc x b) = b*G x + dot w x := by simp only [g,head,Fin.snoc_last]
  have reduced : (∑ b : k, if b ≠ 0 then endpointScalarNormalSlice ψ O H G v w b else 0) = phaseSum ψ T g := by
    unfold phaseSum
    rw [← (Fin.snocEquiv (fun _ : Fin (t+1) ↦ k)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    change (if b ≠ 0 then _ else 0) = ∑ x : Vec k t, if Fin.snoc x b ∈ T then ψ (g (Fin.snoc x b)) else 0
    simp_rw [test,phase]
    by_cases nb : b = 0 <;> simp [nb,endpointScalarNormalSlice]
  refine ⟨g,?_⟩
  rw [singleEndpoint_original_normalization,show (Fintype.card k:ℂ)^f/(Fintype.card k:ℂ) =
    (Fintype.card k:ℂ)⁻¹*(Fintype.card k:ℂ)^f by rw [div_eq_inv_mul],mul_assoc,← reduced]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹*z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases nb : b = 0
  · simp [nb]
  · have domain (a) (x) : geomGrid E.openSet (e.symm (a,x)) ↔ x ∈ O := by
      rw [geomGrid,E.open_eq,over,e.apply_symm_apply]
      rfl
    simpa [nb] using rationalDirections_sliceOrthogonality E e O domain H G form ψ hψ l b

end DimensionGrowth
