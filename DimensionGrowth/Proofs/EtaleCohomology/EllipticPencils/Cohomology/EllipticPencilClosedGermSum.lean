/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualCompatibility
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticPointSum

/-! The rational-point side of the trace formula for the actual twisted
dual. Each local trace uses the geometric Frobenius of its coherent
dual germs, with the character of the original finite field. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
  (F : Type) [Field F] [Fintype F] [Algebra k F] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "ΩF" => AlgebraicClosure F
local notation "A" => FixedSquareEllipticOpen.Ring m d e

/-- The trace on the specialization of the inverse limit of the stalks,
at an actual field-valued point of the open. -/
def fieldPointDualGermTrace (x : fieldPoints m d e F) : ℂ := by
  let f : A →ₐ[k] F := Spec.homEquivAlgHom x
  let t := f (parameter m d e)
  let over := parameterEvaluation m d e F f
  let r := exists_root k ΩF (algebraMap F ΩF t)
  let b := evaluationCompatibleBases (Ω := ΩF) m d e t f.toRingHom over
  letI := (specialize k ι ψ).toAlgebra
  exact ι (LinearMap.trace Coeff _ (specializedDualGermAction m d e t f.toRingHom over r.choose_spec b ι ψ
    (arithmeticFrobenius F ΩF)⁻¹))

theorem fieldPointDualGermTrace_eq (odd : ringChar F ≠ 2) (x : fieldPoints m d e F) :
    fieldPointDualGermTrace m d e F ι ψ x =
      ι (LinearMap.trace Coeff _ (fieldPointFrobenius m d e F ι ψ x)) := by
  let f : A →ₐ[k] F := Spec.homEquivAlgHom x
  let t := f (parameter m d e)
  let r := exists_root k ΩF (algebraMap F ΩF t)
  let b := evaluationCompatibleBases (Ω := ΩF) m d e t f.toRingHom (parameterEvaluation m d e F f)
  exact (specializedDualGerm_closedTraceAndWeight m d e t f.toRingHom (parameterEvaluation m d e F f)
    r.choose_spec b ι ψ odd).1.trans
    (twistedFibre_closedTraceAndWeight (Ω := ΩF) m d e ι ψ t f.toRingHom (parameterEvaluation m d e F f) odd).1.symm

/-- At every finite extension, all the actual local traces sum to the
elliptic Fourier coefficient, with each smooth parameter counted once. -/
theorem fieldPointDualGerm_traceSum (odd : ringChar F ≠ 2) :
    letI := Fintype.ofFinite (fieldPoints m d e F)
    (∑ x : fieldPoints m d e F, fieldPointDualGermTrace m d e F ι ψ x) =
      ∑ t : F with (fixedSquareDoubleCover (algebraMap k F m) (algebraMap k F d) (algebraMap k F e) t).curve.IsElliptic,
        ψ (Algebra.trace k F t) *
          ((fixedSquareDoubleCover (algebraMap k F m) (algebraMap k F d) (algebraMap k F e) t).curve.frobeniusTrace : ℂ) := by
  let := Fintype.ofFinite (fieldPoints m d e F)
  exact (Finset.sum_congr rfl (fun x _ ↦ fieldPointDualGermTrace_eq m d e F ι ψ odd x)).trans
    (fieldPoint_traceSum m d e F ι ψ odd)

end DimensionGrowth.FixedSquareEllipticOpen
