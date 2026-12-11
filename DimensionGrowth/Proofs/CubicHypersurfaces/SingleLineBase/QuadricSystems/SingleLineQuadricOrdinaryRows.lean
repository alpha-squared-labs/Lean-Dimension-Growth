/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The independent ruling term of `Claim.singleLineSurfaceImage` as a scalar sum in the original
eight residue-field coordinates of a rationally presented normal block. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling

namespace SquareProjection
variable {k : Type} [Field k] [Fintype k] {M : NormalForms (Alg k) 4 4} (B : SquareProjection M)

def ordinaryScalarPiece (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4))
    (H : NormalForms k 4 4) (ψ : AddChar k ℂ) (u : Vec k (8+8)) : ℂ :=
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  if geomGrid B.ordinaryBase z then
    scalarPiece ψ F {x | H.mapValue (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) (front u) (back u)
  else 0

end SquareProjection

/-- For either rank of the mixed quadric, the independent ordinary ruling
has the four claimed amplitude/codimension pairs, uniformly over every
residue field of sufficiently large characteristic. The projection can be
chosen from the original single-line and binary-square hypotheses. -/
theorem quadricOrdinary_originalRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (H : NormalForms k 4 4)
        (M : NormalForms (Alg k) 4 4), (∀ i,M.outputs i=geometric (H.outputs i)) →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      singleLine M.base → M.hasBinarySquareOutputs → ∃ B : SquareProjection M,∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (B.ordinaryScalarPiece F e H ψ) [(7/2,0),(4,2),(9/2,4),(5,6)] d C := by
  obtain ⟨s,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 4 4
  obtain ⟨C,b,p,pos,rowsT⟩ := SquareProjection.ordinaryTraceRows A fourier trace betti s
  refine ⟨C,16+b,p,pos,?_⟩
  intro k _ _ high F e H M defn form line square
  obtain ⟨B⟩ := squareProjection_exists M line square
  refine ⟨B,?_⟩
  intro ψ nt
  let T := endpointTwists H M
  obtain ⟨size,_⟩ := inputs k H M defn
  have output z x : T.D z x=segreEndpointCoefficients M (front (n:=4) z) x :=
    (twist_output_value (algebraMap k (Alg k)) H M z x).trans
      (congrArg (fun v ↦ Fin.append (back x 1 • v) (front x)) (funext fun i ↦ congrArg (eval _) (defn i).symm))
  have bounds := rowsT k high M B T ψ (fun _ ↦ Set.Subset.rfl) output nt size rfl
  rw [ExceptionalFour.traceTable_values] at bounds
  let L := normalPair_twistFrame e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective bounds
  intro u
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  have pair : L.toLinearMap u=Fin.append z w := normalPair_twistFrame_apply e u
  rw [pair]
  have head : front (n:=8) (Fin.append z w)=z := funext (Fin.append_left z w)
  by_cases hz : geomGrid B.ordinaryBase z
  · simp only [SquareProjection.ordinaryPart,head,hz,ite_true,SquareProjection.ordinaryScalarPiece,show
      Fin.append (e (front u)).2 (normalCovector e (back u))=z from rfl]
    rw [maskedEndpointPair_trace F e H M defn form ψ nt,endpointTwists_trace H M ψ z w]
    let q := (Fintype.card k:ℝ)
    have qp : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    change q⁻¹^2*q^4*‖twoEndpointTrace H M ψ z w‖≤q^2*‖twoEndpointTrace H M ψ z w‖
    exact le_of_eq (congrArg (·*‖twoEndpointTrace H M ψ z w‖) (by field_simp : q⁻¹^2*q^4=q^2))
  · simp only [SquareProjection.ordinaryPart,head,hz,ite_false,SquareProjection.ordinaryScalarPiece,show
      Fin.append (e (front u)).2 (normalCovector e (back u))=z from rfl,le_refl]

end DimensionGrowth.SingleLineOrdinaryRuling
