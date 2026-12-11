/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOpenOrthogonality
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointReducedFibre

/-! On the nonzero-output mask of the eight-variable endpoint estimates the reduced pair phase is
the actual geometric fibre of the Fourier family in its row tables. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] {n f t : ℕ}

/-- The two-endpoint Fourier family used by both eight-variable row tables.
Its parameters are the normal displacement and free frequency followed
by the free displacement and normal frequency. -/
@[expose] def nonzeroOutputPairTwists (H : NormalForms k t f) (M : NormalForms (Alg k) t f) :
    Twists k (t+f) (t+2) (f+t) where
  domain z := twoEndpointFiber M (front z) (back z)
  phase := twoEndpointResidualPolynomial H
  outputs := twoEndpointOutputPolynomials H

theorem nonzeroOutput_reducedPair_eq_fibre (E : Endpoint k n f t)
    (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (forms : E.H=M.outputs) (over : ∀ i,M.outputs i=geometric (H.outputs i))
    (residual : E.G=geometric H.residual) (mask : E.normalOpen={x | M.mapValue x≠0})
    (h l : Vec k n) :
    E.reduced h l true = (nonzeroOutputPairTwists H M).family.geometricFibre
      (normalPair_twistFrame E.frame (Fin.append (extendVec (algebraMap k (Alg k)) h)
        (extendVec (algebraMap k (Alg k)) l))) := by
  let j := algebraMap k (Alg k)
  let u := E.frame (extendVec j h)
  let v := normalCovector E.frame (extendVec j l)
  let w := tangentCovector E.frame (extendVec j l)
  let z := Fin.append u.2 v
  let a := Fin.append u.1 w
  let T := endpointTwists H M
  have par : normalPair_twistFrame E.frame (Fin.append (extendVec j h) (extendVec j l))=Fin.append z a := by
    rw [normalPair_twistFrame_apply]
    rw [show front (n:=n) (Fin.append (extendVec j h) (extendVec j l))=extendVec j h from
      funext (Fin.append_left _ _),show back (m:=n) (Fin.append (extendVec j h) (extendVec j l))=extendVec j l from
      funext (Fin.append_right _ _)]
  have p : front (n:=f) z=u.2 := funext (Fin.append_left _ _)
  have freq : back (m:=t) z=v := funext (Fin.append_right _ _)
  have dom : (E.reduced h l true).domain 0=T.domain z := by
    ext q
    change _ ↔ q∈twoEndpointFiber M (front z) (back z)
    rw [p,freq,pairedEndpoint_reduced_mem]
    simp only [scalars,ite_true,pairedEndpointCoefficient,forms,mask,Set.mem_ofPred_eq]
    change _ ↔ back q 0*back q 1*(back q 0+back q 1)≠0 ∧ M.mapValue (front q)≠0 ∧
      M.mapValue (front q+u.2)≠0 ∧ _= -v
    simp only [mul_ne_zero_iff,and_assoc,add_eq_zero_iff_eq_neg]
    rfl
  have val (q : Vec (Alg k) (t+2)) : (E.reduced h l true).value 0 q =
      eval (Fin.append z q) (geometric T.phase)+dot a (T.D z q) := by
    have ph := twist_phase_value j H M z q
    have out := twist_output_value j H M z q
    rw [p] at ph out
    change _ = eval (Fin.append z q) (geometric T.phase) + dot a
      (fun i ↦ eval (Fin.append z q) (geometric (T.outputs i)))
    change _ = eval (Fin.append z q) (map j (endpointTwists H M).phase) + dot a
      (fun i ↦ eval (Fin.append z q) (map j ((endpointTwists H M).outputs i)))
    rw [ph,out]
    have split (x : Vec (Alg k) f) (y : Vec (Alg k) t) :
        dot a (Fin.append x y)=dot u.1 x+dot w y := by
      rw [dot,Fin.sum_univ_add (a:=f) (b:=t)]
      simp [a,dot,-Fin.natAdd_eq_addNat]
    rw [split]
    change _ + _ + back q 1 * dot u.1 _ + dot (extendVec j l) (E.frame.symm (0,front q)) = _
    rw [forms,residual,endpoint_dualFrame]
    have scale : ∀ x : Vec (Alg k) f, dot u.1 (back q 1 • x)=back q 1*dot u.1 x := fun _ ↦ dotProduct_smul ..
    rw [scale]
    change _ + _ + _ + (v ⬝ᵥ 0+w ⬝ᵥ front q)=_
    simp only [over,dotProduct_zero,zero_add,geometric,add_assoc]
    rfl
  rw [par]
  change E.reduced h l true = T.family.geometricFibre (Fin.append z a)
  unfold Phase.geometricFibre Twists.family Endpoint.reduced
  rw [Phase.mk.injEq]
  simp only [show front (n:=f+t) (Fin.append z a)=z from funext (Fin.append_left _ _),
    show back (m:=t+f) (Fin.append z a)=a from funext (Fin.append_right _ _)]
  refine ⟨funext (fun _ ↦ by simpa only [Endpoint.reduced] using dom),funext (fun _ ↦ funext val),?_⟩
  ext
  simp [T,endpointTwists,geometric]

/-- Geometric orthogonality uses a degree cutoff for the Fourier family defining the support of
the rows at the original parameters. -/
theorem nonzeroOutput_pairBound_of_open (A : EtaleData) (orth : EndpointOrthogonality.OpenEndpointOrthogonality A)
    (fibre : GeometricFibreRanks A) (b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      ∀ (n f t : ℕ) (E : Endpoint k n f t) (H : NormalForms k t f) (M : NormalForms (Alg k) t f),
      E.H=M.outputs → (∀ i,M.outputs i=geometric (H.outputs i)) → E.G=geometric H.residual →
      E.normalOpen={x | M.mapValue x≠0} → complexity E.openSet b → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (h l : Vec k n) (d : ℕ),
      (∀ i>d, A.rank (nonzeroOutputPairTwists H M).family ψ
        (normalPair_twistFrame E.frame (Fin.append (extendVec (algebraMap k (Alg k)) h)
          (extendVec (algebraMap k (Alg k)) l))) i=0) →
      ‖E.original ψ h l true‖≤C*residueSize k^((f:ℝ)-2+d/2) := by
  obtain ⟨p,C,pos,estimate⟩ := orth b
  refine ⟨p,C,pos,?_⟩
  intro k _ _ high n f t E H M forms over residual mask size op ψ nt h l d cut
  apply estimate k high n f t E size.1 size op ψ h l true d nt
  intro i hi
  rw [nonzeroOutput_reducedPair_eq_fibre E H M forms over residual mask h l,←fibre]
  exact cut i hi

end DimensionGrowth
