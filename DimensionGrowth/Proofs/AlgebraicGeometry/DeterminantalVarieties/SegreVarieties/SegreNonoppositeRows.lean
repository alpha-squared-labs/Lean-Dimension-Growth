/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTraceRows
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The nonopposite-scalar contribution of the rank-one determinant
section in its original eight variables. The mask is chosen before the
additive character and is valid for conjugate binary factors. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem trilinear_nonoppositeRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (p z b : ℕ) (C : ℝ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8),
      max 3 p<ringChar k → F.IsHomogeneous 3 → determinantSection (geometric F) 1 →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z z ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ, ψ≠1 →
        rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
          scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u))
          segreNonoppositeTable b C := by
  obtain ⟨C,b,p,pos,estimate⟩ := trilinear_nonoppositeTraceRows A fourier trace betti
  refine ⟨p,17,16+b,C,pos.le,?_⟩
  intro k _ _ F char hom model
  have large : 3<ringChar k := (le_max_left ..).trans_lt char
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun eq ↦ (hi.trans_lt large).not_ge
    (Nat.le_of_dvd lo ((ringChar.spec k j).mp eq))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨e,H,M,defn,form,geo,base⟩ := trilinear_rationalPolynomialFrame F hom model
  have cod : codimAtLeast {x | M.mapValue x=0} 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=2) base⟩
  obtain ⟨Z,cx,dim,mask⟩ := normalOutput_deletedLocus e H M defn cod
  refine ⟨Z,cx,dim,?_⟩
  intro ψ nt
  have rowsD := estimate k ((le_max_right ..).trans_lt char) H M defn geo ψ nt
  let L := normalPair_twistFrame e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective rowsD
  intro u
  by_cases zero : front u=0
  · simp only [zero,ite_true,norm_zero,norm_nonneg]
  rw [ite_eq_right zero,mask,maskedEndpointPair_trace F e H M defn form ψ nt]
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  have pair : L.toLinearMap u=Fin.append z w := normalPair_twistFrame_apply e u
  rw [pair,show front (Fin.append z w)=z from funext (Fin.append_left z w),
    show back (Fin.append z w)=w from funext (Fin.append_right z w)]
  let q := (Fintype.card k:ℝ)
  have qp : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q⁻¹^2*q^4*‖twoEndpointTrace H M ψ z w‖≤q^2*‖twoEndpointTrace H M ψ z w‖
  exact le_of_eq (congrArg (·*‖twoEndpointTrace H M ψ z w‖) (by field_simp : q⁻¹^2*q^4=q^2))

end DimensionGrowth
