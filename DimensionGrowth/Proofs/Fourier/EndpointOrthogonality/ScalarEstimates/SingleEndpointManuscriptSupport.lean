/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality

/-! Exact frequency support and the single-transform estimate on the
locally closed domains over the original finite field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth
open EllipticArtinSchreier

/-- For either endpoint sum, an empty geometric scalar incidence forces
exact cancellation over the ground field, including for nonsplit frames. -/
theorem Endpoint.original_zero_of_empty_locallyClosed_incidence {k : Type} [Field k] [Fintype k]
    {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool) (base : EtaleData)
    (ι : Coeff →+* ℂ) (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (size : ∃ b, complexity E.openSet b) (mask : EndpointOrthogonality.LocallyClosedMask E.openSet)
    (empty : ¬ ((E.reduced h l pair).domain 0).Nonempty) : E.original ψ h l pair = 0 := by
  let H := base.withGeometricRanks ι
  let A := E.originalScalarPhase h l pair
  obtain ⟨low,shift⟩ := E.locallyClosedScalarCompactShift h l pair size mask curves odd ι ψ nt
  have vanish (i : ℕ) : H.rank A ψ 0 i = 0 := by
    rw [E.geometricRanks_originalScalar h l pair size base odd ι ψ i]
    have zero : IsZero (E.originalScalarCompactModule h l pair size odd ι ψ i) := by
      by_cases hi : i < 2*f
      · exact low i hi
      · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
        apply IsZero.of_iso _ (shift q).some
        rw [Endpoint.reducedScalarCompactModule,geometricPolynomialCompactModule,dite_eq_right empty]
        exact isZero_zero _
    have := ModuleCat.isZero_iff_subsingleton.mp zero
    exact finrank_zero_of_subsingleton
  obtain ⟨b,hb⟩ := size
  obtain ⟨B,bounded⟩ := Endpoint.originalScalarPhase_bounded n b
  let j := Algebra.ofId k (Alg k)
  obtain ⟨degrees,formula⟩ := trace k 0 (2+n) A ψ odd (E.originalScalarPhase_definedOver h l pair)
    ⟨B,bounded k f t E h l pair hb⟩ nt k j 0
  have par : extendVec j.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim _ _
  have eig (i) : (base.withGeometricRanks ι).eigenvalues A ψ j 0 i = 0 :=
    Multiset.card_eq_zero.mp ((degrees i).1.trans (par.symm ▸ vanish i))
  rw [E.originalScalarPhase_trace]
  have sum : extensionSum A j ψ 0 = 0 := by
    rw [formula]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [eig i,Multiset.sum_zero,mul_zero]
  rw [sum,mul_zero]

/-- Uniform support in codimension at least f-t. On each frequency the
exponent is f-1+d for any bound d on its single scalar incidence dimension. -/
theorem singleEndpoint_locallyClosed_frequencySupport (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (f t b : ℕ) :
    ∃ (C : ℝ) (p₀ B : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k (f+t) f t), complexity E.openSet b → EndpointOrthogonality.LocallyClosedMask E.openSet →
      ∃ S : Set (Vec (Alg k) (f+t)), complexity S B ∧ codimAtLeast S (f-t) ∧
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ l : Vec k (f+t),
        (¬geomGrid S l → E.original ψ 0 l false = 0) ∧
        ∀ d : ℕ, dimAtMost (singleEndpointIncidence E
          (normalCovector E.frame (extendVec (algebraMap k (Alg k)) l))) d →
          ‖E.original ψ 0 l false‖ ≤ C * residueSize k ^ ((f:ℝ)-1+d) := by
  obtain ⟨p,C,_,estimate⟩ := EndpointOrthogonality.locallyClosedNonsplitOrthogonality base ι curves trace betti b
  obtain ⟨B,support⟩ := singleEndpoint_supportGeometry f t
  refine ⟨C,max p 2,B,?_⟩
  intro k _ _ large E size mask
  have odd : ringChar k ≠ 2 := by omega
  obtain ⟨S,cx,codim,frequency⟩ := support k E
  refine ⟨S,cx,codim,?_⟩
  intro ψ nt l
  constructor
  · intro outside
    apply E.original_zero_of_empty_locallyClosed_incidence 0 l false base ι curves trace odd ψ nt ⟨b,size⟩ mask
    rintro ⟨z,hz⟩
    exact outside (frequency _ ⟨_,((singleEndpoint_reduced_mem E l z).mp hz).1⟩)
  · intro d dim
    have bound := estimate k (lt_of_le_of_lt (le_max_left ..) large) (f+t) f t E size.1 size mask ψ 0 l false
      (2*d) nt (fun _ hi ↦ E.geometricRanks_reduced_above_dimension 0 l false ⟨b,size⟩ base odd ι ψ
        (singleEndpoint_reduced_dimension E l d dim) hi)
    simpa only [Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat,
      show (2:ℝ)*d/2 = d by ring] using bound

/-- The single-endpoint Fourier transform for four normal variables on Zariski-open masks, with
the support and exponent of `Claim.fourNormalSingle`. -/
theorem fourNormalSingle_on_open_of_geometricSources (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (f b : ℕ) :
    ∃ (C : ℝ) (p₀ B : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k (f+4) f 4) (ψ : AddChar k ℂ), ψ ≠ 1 → complexity E.openSet b →
      algebraicSet E.openSetᶜ → (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S B ∧ codimAtLeast S (f-4) ∧
        ∀ l : Vec k (f+4), ‖E.original ψ 0 l false‖ ≤ C * residueSize k^(f+1) ∧
          (¬geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,p,B,support⟩ := singleEndpoint_locallyClosed_frequencySupport base ι curves trace betti f 4 b
  refine ⟨C,p,B,?_⟩
  intro k _ _ good E ψ nt size mask dim
  obtain ⟨S,cx,codim,estimate⟩ := support k good E size (EndpointOrthogonality.locallyClosedMask_of_open mask)
  refine ⟨S,cx,codim,fun l ↦ ⟨?_,(estimate ψ nt l).1⟩⟩
  have exponent : (f:ℝ)-1+((2:ℕ):ℝ) = ((f+1:ℕ):ℝ) := by push_cast; ring
  simpa only [exponent,Real.rpow_natCast] using (estimate ψ nt l).2 2 (dim _)

end DimensionGrowth
