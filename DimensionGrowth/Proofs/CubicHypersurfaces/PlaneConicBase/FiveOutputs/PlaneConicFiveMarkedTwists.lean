/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFivePairFamily
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointReducedFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFivePairFamily
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport

/-! Fourier support at the actual two marked endpoints of `Claim.skewLinesOrConic`. Freeze
the geometric conic and cubic over the original residue field before
measuring the strata in its nine base and nine frequency coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.PlaneConicFive

variable {k : Type} [Field k]

def pairDomain (A : Mat k 3) (z : Vec k (4+5)) : Set (Vec k PairPoint) :=
  let p := front (n:=5) z
  let v := back (m:=4) z
  {u | let x := front (n:=2) u
       let b := back u 0
       let r := back u 1
       scalars true b r ∧ x 0≠0 ∧ (x+p) 0≠0 ∧
         b • planeConicFiveValues A x+r • planeConicFiveValues A (x+p)+v=0}

def pairOutputs (A : Mat k 3) (z : Vec k (4+5)) (u : Vec k PairPoint) : Vec k (5+4) :=
  Fin.append (back u 1 • planeConicFiveValues A (front u+front z)) (front u)

def pairPhase (A : Mat (Alg k) 3) (G : Poly (Alg k) 4) (z w : Vec (Alg k) 9) : Phase k 0 PairPoint where
  domain _ := pairDomain A z
  value _ u := eval (Fin.append z u) (pairedCubicResidual 5 G)+dot w (pairOutputs A z u)

private theorem frozen (A : Mat (Alg k) 3) (z : Vec (Alg k) (4+5)) :
    let y := Fin.append (matrixCoordinates A) z
    (pairTwists k).domain y=pairDomain A z ∧ ∀ u,(pairTwists k).D y u=pairOutputs A z u := by
  intro y
  have c : coords y=matrixCoordinates A := funext (Fin.append_left _ _)
  have rest : back (m:=9) y=z := funext (Fin.append_right _ _)
  have p : shift y=front (n:=5) z := congrArg (front (n:=5)) rest
  have v : freq y=back (m:=4) z := congrArg (back (m:=4)) rest
  constructor
  · ext u
    change (mask y u≠0 ∧ relation y u=0) ↔ _
    simp only [mask,relation,point,Bool.false_eq_true,ite_false,ite_true,c,p,v,outputs_matrix,
      mul_ne_zero_iff,pairDomain,Set.mem_ofPred_eq,scalars]
    tauto
  · intro u
    rw [pairTwists_outputs]
    simp [coefficients,point,c,p,outputs_matrix,pairOutputs]

private theorem frozenPhase (A : Mat (Alg k) 3) (G : Poly (Alg k) 4) (z w : Vec (Alg k) 9) :
    (pairTwists k).geometricTwist (rename (Twists.dropCoefficients 9 9 PairPoint) (pairedCubicResidual 5 G))
      (Fin.append (matrixCoordinates A) z) w=pairPhase A G z w := by
  unfold Twists.geometricTwist pairPhase
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ (frozen A z).1,funext fun _ ↦ funext fun u ↦ by
    rw [eval_rename,Twists.dropCoefficients_read,(frozen A z).2],rfl⟩

/-- At rational original parameters this is exactly the reduced phase, including its residual and unit.
Only the marked hyperplane is needed over the residue field. -/
theorem reduced_eq_pairPhase {n : ℕ} (E : Endpoint k n 5 4) (A : Mat (Alg k) 3)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : E.normalOpen={x | x 0≠0}) (h l : Vec k n) :
    let j := algebraMap k (Alg k)
    let d := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    E.reduced h l true=pairPhase A E.G (Fin.append d.2 v) (Fin.append d.1 w) := by
  intro j d v w
  let z := Fin.append d.2 v
  have p : front (n:=5) z=d.2 := funext (Fin.append_left _ _)
  have v' : back (m:=4) z=v := funext (Fin.append_right _ _)
  have domain : (E.reduced h l true).domain 0=pairDomain A z := by
    ext u
    rw [pairedEndpoint_reduced_mem,marked]
    simp only [pairedEndpointCoefficient,out,pairDomain,Set.mem_ofPred_eq,p,v',d,v,j]
  have same (u) : (E.reduced h l true).value 0 u=(pairPhase A E.G z (Fin.append d.1 w)).value 0 u := by
    have residual := pairedCubicResidual_eval (RingHom.id (Alg k)) 5 E.G z u
    simp only [MvPolynomial.map_id,p] at residual
    change _=eval (Fin.append z u) (pairedCubicResidual 5 E.G)+dot (Fin.append d.1 w) (pairOutputs A z u)
    rw [residual]
    have split (a c : Vec (Alg k) 5) (b e : Vec (Alg k) 4) :
        dot (Fin.append a b) (Fin.append c e)=dot a c+dot b e := by
      rw [dot,Fin.sum_univ_add (a:=5) (b:=4)]
      simp [dot,-Fin.natAdd_eq_addNat]
    rw [pairOutputs,p,split]
    change _ + _ + back u 1*dot d.1 (fun i ↦ eval (front u+d.2) (E.H i)) +
      dot (extendVec j l) (E.frame.symm (0,front u))=_
    rw [out,endpoint_dualFrame]
    have scale : dot d.1 (back u 1 • planeConicFiveValues A (front u+d.2))=
        back u 1*dot d.1 (planeConicFiveValues A (front u+d.2)) := dotProduct_smul ..
    rw [scale]
    change _ + _ + _ + (v ⬝ᵥ 0 + w ⬝ᵥ front u)=_
    rw [dotProduct_zero,zero_add,add_assoc]
    rfl
  unfold Endpoint.reduced pairPhase
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ domain,funext fun _ ↦ funext same,rfl⟩

def stalkLayer [Fintype k] (H : EtaleData) (A : Mat (Alg k) 3) (G : Poly (Alg k) 4)
    (ψ : AddChar k ℂ) (e i : ℕ) : Set (Vec (Alg k) (9+9)) :=
  joint fun z ↦ {w | affineDim (pairDomain A z)=e ∧ H.rank (pairPhase A G z w) ψ 0 i≠0}

/-- Apply `Claim.fourierSupport` to the same geometric fibres for all base parameters. The
complexity is joint in the eighteen original frame coordinates and uniform in both the conic and
residual cubic. -/
theorem markedStalkSupport (endpoint : Claim.endpointInjection) (H : EtaleData) (fourier : Claim.fourierSupport H) (fibres : GeometricFibreRanks H) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (A : Mat (Alg k) 3) (G : Poly (Alg k) 4),G.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ e i : ℕ,
        complexity (stalkLayer H A G ψ e i) B ∧ ∀ z,affineDim (pairDomain A z)=e →
          let S := {w | H.rank (pairPhase A G z w) ψ 0 i≠0}
          codimAtLeast S (i-e) ∧ (i=2*e → ∀ a : ℕ,(∀ T,topComponent (pairDomain A z) T e →
            a≤finrank (Alg k) (outputDirections (pairOutputs A z) T)) → codimAtLeast S a) := by
  obtain ⟨b,size⟩ := pairTwists_size
  obtain ⟨B,p₀,support⟩ := Twists.geometricTwist_support H fourier fibres Parameters PairPoint 9 b 4
  refine ⟨9+(9+9)+B,p₀,?_⟩
  intro k _ _ high A G hom ψ nt e i
  let Q := rename (Twists.dropCoefficients 9 9 PairPoint) (pairedCubicResidual 5 G)
  have use := support k high (pairTwists k) ψ nt (size k) (pairTwists_finite endpoint k) Q
    ((totalDegree_rename_le ..).trans (pairedCubicResidual_degree 5 G hom)) e i
  have dom (z) := (frozen A z).1
  have phase (z w) := frozenPhase A G z w
  have cx := Twists.joint_slice_complexity (p:=9) (m:=9) _ use.1 (matrixCoordinates A)
  change complexity (stalkLayer H A G ψ e i) _ ∧ _
  refine ⟨by simpa only [stalkLayer,Q,dom,phase,Set.mem_ofPred_eq] using cx,?_⟩
  intro z dim S
  have localBounds := use.2 (Fin.append (matrixCoordinates A) z) ((dom z) ▸ dim)
  simp only [Q,phase,dom] at localBounds
  refine ⟨localBounds.1,fun eq a cond ↦ localBounds.2 eq a (fun T ht ↦ ?_)⟩
  change a≤finrank (Alg k) (outputDirections ((pairTwists k).D (Fin.append (matrixCoordinates A) z)) T)
  rw [funext (frozen A z).2]
  exact cond T ht

end DimensionGrowth.PlaneConicFive
