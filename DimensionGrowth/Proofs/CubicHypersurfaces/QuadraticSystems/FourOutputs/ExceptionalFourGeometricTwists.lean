/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourGeometricPair
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourFourierLayers
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPairOpenTrace
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The actual reduced phase of `Claim.exceptionalFourOutputModel` as a geometric fibre of a Fourier
family on the same finite field, even if no adapted frame is rational. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.ExceptionalFour

def maskedTwists (k : Type) [Field k] : Twists k 8 6 8 :=
  twoEndpointOpenTwists (normal (0 : Poly k 4) (isHomogeneous_zero ..))
    (normal (0 : Poly (Alg k) 4) (isHomogeneous_zero ..)) {x | x 1≠0}

theorem maskedTwists_size : ∃ B, ∀ (k : Type) [Field k], (maskedTwists k).size B := by
  obtain ⟨B,size⟩ := twoEndpointOpenTwists_size 4 4 6
  refine ⟨B,fun k _ ↦ size k _ _ _ ?_ ?_ ?_⟩
  · intro i; fin_cases i <;> simp [normal,forms,geometric]
  · let Z : Chart (Alg k) 4 := ⟨[],[X 1]⟩
    have eq : {x : Vec (Alg k) 4 | x 1≠0}=Z.carrier := by ext x; simp [Z,Chart.carrier]
    rw [eq]
    exact Chart.complexity_carrier (b:=1) (by simp [Z,Chart.bounded])
  · intro σ x; exact σ.map_ne_zero_iff

theorem maskedTwists_outputs {k : Type} [Field k] (G : Poly (Alg k) 4) (hom : G.IsHomogeneous 3)
    (z : Vec (Alg k) 8) (q : Vec (Alg k) 6) :
    (maskedTwists k).D z q=segreEndpointCoefficients (normal G hom) (front (n:=4) z) q := by
  apply (twoEndpointOutputPolynomials_eval (algebraMap k (Alg k))
    (normal (0 : Poly k 4) (isHomogeneous_zero ..)) z q).trans
  unfold segreEndpointCoefficients
  apply congrArg (fun v : Vec (Alg k) 4 ↦ Fin.append (back (m:=4) q (1:Fin 2) • v) (front (n:=2) q))
  funext i
  change eval _ (geometric (forms k i)) = eval _ (forms (Alg k) i)
  congr 1
  fin_cases i <;> simp [forms,geometric]

theorem maskedTwists_finite (k : Type) [Field k] : (maskedTwists k).finiteFibres := by
  let M := normal (0 : Poly (Alg k) 4) (isHomogeneous_zero ..)
  intro z w
  apply Set.Subsingleton.finite
  intro q h q' h'
  apply twoEndpointFiber_injOn M _ _ h.1.1 h'.1.1
  exact (splitEndpointCoordinates (Alg k) 4 4).symm.injective
    ((maskedTwists_outputs 0 (isHomogeneous_zero ..) z q).symm.trans
      (h.2.trans (h'.2.symm.trans (maskedTwists_outputs 0 (isHomogeneous_zero ..) z q'))))

/-- No cohomological comparison enters this equality. The geometric free
displacement and transverse frequency, in that order, are the dual variables.
The residual cubic occurs only in the base polynomial. -/
theorem reduced_eq_geometricTwist {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 4 4)
    (outputs : E.H=forms (Alg k)) (mask : E.normalOpen={x | x 1≠0}) (h l : Vec k n) :
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    E.reduced h l true = (maskedTwists k).geometricTwist (twoEndpointResidualPolynomial (normal E.G E.cubic))
      (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro j u v w
  let z := Fin.append u.2 v
  let M := normal E.G E.cubic
  let T := maskedTwists k
  have p : front (n:=4) z=u.2 := funext (Fin.append_left u.2 v)
  have freq : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have domain : (E.reduced h l true).domain 0=T.domain z := by
    ext q
    change _ ↔ q ∈ twoEndpointFiber M (front z) (back z) ∧ front q 1≠0 ∧ (front q+front z) 1≠0
    rw [p,freq]
    refine ⟨fun mem ↦ endpoint_pairDomain E outputs (fun x hx ↦ (mask ▸ hx : x ∈ {x : Vec (Alg k) 4 | x 1≠0})) h l mem,?_⟩
    rintro ⟨inc,left,right⟩
    apply (pairedEndpoint_reduced_mem E h l q).mpr
    refine ⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using inc.1,
      mask ▸ left,mask ▸ right,?_⟩
    unfold pairedEndpointCoefficient
    rw [outputs]
    exact add_eq_zero_iff_eq_neg.mpr inc.2.2.2
  have same (q) : (E.reduced h l true).value 0 q =
      (T.geometricTwist (twoEndpointResidualPolynomial M) z (Fin.append u.1 w)).value 0 q := by
    have residual := twoEndpointResidualPolynomial_eval (RingHom.id (Alg k)) M z q
    simp only [MvPolynomial.map_id,p] at residual
    have read := maskedTwists_outputs E.G E.cubic z q
    rw [p] at read
    change _ = eval (Fin.append z q) (twoEndpointResidualPolynomial M) + dot (Fin.append u.1 w) (T.D z q)
    rw [residual,read]
    have split (a b c d : Vec (Alg k) 4) : dot (Fin.append a b) (Fin.append c d)=dot a c+dot b d := by
      rw [dot,Fin.sum_univ_add (a:=4) (b:=4)]
      simp [dot,-Fin.natAdd_eq_addNat]
    change _ = _ + dot (Fin.append u.1 w) (Fin.append (back q 1 • M.mapValue (front q+u.2)) (front q))
    rw [split]
    change _ + _ + back q 1*dot u.1 (fun i ↦ eval (front q+u.2) (E.H i)) +
      dot (extendVec j l) (E.frame.symm (0,front q)) = _
    rw [outputs,endpoint_dualFrame]
    have scale : dot u.1 (back q 1 • M.mapValue (front q+u.2))=back q 1 * dot u.1 (M.mapValue (front q+u.2)) := dotProduct_smul ..
    rw [scale]
    change _ + _ + _ + (v ⬝ᵥ 0 + w ⬝ᵥ front q) = _
    rw [dotProduct_zero,zero_add]
    dsimp only [M,normal,NormalForms.mapValue,u,j,w]
    rw [add_assoc]
    rfl
  unfold Endpoint.reduced Twists.geometricTwist
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ domain,funext fun _ ↦ funext same,rfl⟩

end DimensionGrowth.ExceptionalFour
