/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOriginalMask
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The five-ternary branch of the eight-variable endpoint estimates on its original eight
variables. The discarded locus is fixed before the additive character.
No normal form or split projective base is required over the residue field. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Transfer any trace proof in a rationally adapted frame to the same
original deleted set and the original displacement and frequency coordinates. -/
theorem fiveTernary_deletedRows_of_frameTrace {k : Type} [Field k] [Fintype k]
    {b : ℕ} {C : ℝ} (F : Poly k 8) (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3))
    (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5) (defn : ∀ i,M.outputs i=geometric (H.outputs i))
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (use : ∀ ψ : AddChar k ℂ, ψ≠1 → ∀ D : Vec k (8+8) → ℂ,
      (∀ u, ‖D u‖≤residueSize k^3*‖twoEndpointTrace H M ψ (front u) (back u)‖) →
        rows D fiveTernaryNonoppositeTable b C) :
    ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
      rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
        scalarPiece ψ F {x|¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u))
        fiveTernaryNonoppositeTable (16+b) C := by
  obtain ⟨Z,cz,dz,mask⟩ := fiveTernary_originalMask e H M defn
  refine ⟨Z,cz,dz,?_⟩
  intro ψ nt
  let q := Fintype.card k
  let D (u : Vec k (8+8)) := (q:ℂ)^3*twoEndpointTrace H M ψ (front u) (back u)
  have bd (u) : ‖D u‖=residueSize k^3*‖twoEndpointTrace H M ψ (front u) (back u)‖ := by
    simp only [D,norm_mul,norm_pow,Complex.norm_natCast,q,residueSize]
  have rowsD := use ψ nt D (fun u ↦ (bd u).le)
  let L := normalPair_twistFrame e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective rowsD
  intro u
  by_cases zero : front u=0
  · simp only [zero,ite_true,norm_zero,norm_nonneg]
  rw [ite_eq_right zero,mask,maskedEndpointPair_trace F e H M defn form ψ nt]
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  have pair : L.toLinearMap u=Fin.append z w := normalPair_twistFrame_apply e u
  rw [pair,bd,show front (Fin.append z w)=z from funext (Fin.append_left z w),
    show back (Fin.append z w)=w from funext (Fin.append_right z w)]
  rw [norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change (q:ℝ)⁻¹^2*q^5*‖twoEndpointTrace H M ψ z w‖≤(q:ℝ)^3*‖twoEndpointTrace H M ψ z w‖
  have qp : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact le_of_eq (congrArg (·*‖twoEndpointTrace H M ψ z w‖) (by field_simp : (q:ℝ)⁻¹^2*q^5=(q:ℝ)^3))

/-- In the five-ternary presentation the normalized nonopposite scalar
piece has rows (3,0), (4,1), (9/2,4), (5,6), with constants uniform in
the field and the cubic. The only cohomological inputs are the indicated
trace, Betti, and Fourier-support statements. -/
theorem fiveTernary_nonoppositeRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (p z b : ℕ) (C : ℝ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8),
      max 3 p<ringChar k → F.IsHomogeneous 3 → geomNormal F 3 5 (fun _ ↦ True) →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z z ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
          scalarPiece ψ F {x|¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u))
          fiveTernaryNonoppositeTable b C := by
  obtain ⟨C,b,p,cp,use⟩ := fiveTernary_traceRows A fourier trace betti
  refine ⟨p,17,16+b,C,cp.le,?_⟩
  intro k _ _ F large hom geom
  have odd : 2<ringChar k := by omega
  let : NeZero (2:k) := ⟨fun zero ↦ odd.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using zero)))⟩
  obtain ⟨e,H,M,defn,form⟩ := fiveTernary_rationalPolynomialFrame F hom geom
  exact fiveTernary_deletedRows_of_frameTrace F e H M defn form (use k ((le_max_right ..).trans_lt large) H M defn)

end DimensionGrowth
