/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityDisplacedScalarMasks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude

/-! Trace estimates for a fixed shifted cubic on locally closed subdomains.
The normalization and character use the original finite field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth.Endpoint
open EllipticArtinSchreier EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

def displacedScalarPhase (s h l : Vec k n) (pair : Bool) : Phase k 0 (2+n) :=
  polynomialPhase (E.originalScalarDomain s pair) (E.originalScalarPolynomial h l)

theorem displacedScalarPhase_definedOver (s h l : Vec k n) (pair : Bool) :
    (E.displacedScalarPhase s h l pair).definedOver := by
  apply polynomialPhase_definedOver
  exact fun σ x ↦ ((E.originalScalarPhase_definedOver s l pair) σ 0 x).1

theorem displacedScalarPhase_bounded (n b : ℕ) : ∃ B, ∀ (k : Type) [Field k] (f t : ℕ)
    (E : Endpoint k n f t) (s h l : Vec k n) (pair : Bool), complexity E.openSet b →
    (E.displacedScalarPhase s h l pair).bounded B := by
  obtain ⟨D,dom⟩ := originalScalarPhase_bounded n b
  obtain ⟨B,poly⟩ := geometricPolynomialPhase_bounded (2+n) D 4
  exact ⟨B,fun k _ f t E s h l pair size ↦ poly k _ _
    (Phase.nullaryDomain_complexity (dom k f t E s l pair size)) (E.originalScalarPolynomial_degree h l)⟩

variable [Fintype k]

def displacedSum (ψ : AddChar k ℂ) (s h l : Vec k n) (pair : Bool) : ℂ :=
  (Fintype.card k : ℂ) ^ (if pair then (-2 : ℤ) else -1) *
    extensionSum (E.displacedScalarPhase s h l pair) (Algebra.ofId k (Alg k)) ψ 0

theorem displacedSum_self (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) :
    E.displacedSum ψ h h l pair = E.original ψ h l pair :=
  (E.originalScalarPhase_trace ψ h l pair).symm

variable (s h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (loc : LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain s pair))
    (base : EtaleData)

include size odd in
theorem geometricRanks_displacedOriginal (i : ℕ) :
    (base.withGeometricRanks ι).rank (E.displacedScalarPhase s h l pair) ψ 0 i =
      finrank Coeff (E.displacedOriginalCompactModule s h l pair size odd ι ψ i) :=
  geometricRanks_polynomial _ _ _ base odd ι ψ i

include size curves odd nt loc in
/-- Empty incidence gives exact vanishing even without a uniform Betti bound. -/
theorem displacedSum_zero_of_empty (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (empty : ¬ (E.displacedIncidence s h l pair).Nonempty) : E.displacedSum ψ s h l pair = 0 := by
  obtain ⟨low,shift⟩ := E.displacedScalarCompactShift s h l pair size curves odd ι ψ nt loc
  let A := E.displacedScalarPhase s h l pair
  have vanish (i) : (base.withGeometricRanks ι).rank A ψ 0 i = 0 := by
    rw [E.geometricRanks_displacedOriginal s h l pair size odd ι ψ base]
    have zero : IsZero (E.displacedOriginalCompactModule s h l pair size odd ι ψ i) := by
      by_cases hi : i < 2*f
      · exact low _ hi
      · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
        apply IsZero.of_iso _ (shift q).some
        rw [displacedReducedCompactModule,geometricPolynomialCompactModule,dite_eq_right empty]
        exact isZero_zero _
    have := ModuleCat.isZero_iff_subsingleton.mp zero
    exact finrank_zero_of_subsingleton
  obtain ⟨b,hb⟩ := size
  obtain ⟨B,bounded⟩ := displacedScalarPhase_bounded n b
  let j := Algebra.ofId k (Alg k)
  obtain ⟨degrees,formula⟩ := trace k 0 (2+n) A ψ odd (E.displacedScalarPhase_definedOver s h l pair)
    ⟨B,bounded k f t E s h l pair hb⟩ nt k j 0
  have par : extendVec j.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim _ _
  have eig (i) : (base.withGeometricRanks ι).eigenvalues A ψ j 0 i = 0 :=
    Multiset.card_eq_zero.mp ((degrees i).1.trans (par.symm ▸ vanish i))
  have sum : extensionSum A j ψ 0 = 0 := by
    rw [formula]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [eig i,Multiset.sum_zero,mul_zero]
  exact (congrArg (_ * ·) sum).trans (mul_zero _)

/-- Uniform degree cutoff for independently displaced domains and polynomials.
The upper bound d is allowed to vary with the displacement and frequency. -/
theorem displacedSum_dimension_bound (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (n b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (k : Type) [Field k] [Fintype k], p < ringChar k →
      ∀ (f t : ℕ) (E : Endpoint k n f t) (s h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ),
        ψ ≠ 1 → complexity E.openSet b →
        LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain s pair) →
        ∀ d : ℕ, dimAtMost (E.displacedIncidence s h l pair) d →
        ‖E.displacedSum ψ s h l pair‖ ≤ C * residueSize k^((f:ℝ)-(if pair then 2 else 1)+d) := by
  obtain ⟨B,bounded⟩ := displacedScalarPhase_bounded n b
  let H := base.withGeometricRanks ι
  obtain ⟨C,p,estimate⟩ := extensionSum_of_geometricRank H trace betti B
  refine ⟨max 2 p,C,by positivity,?_⟩
  intro k _ _ good f t E s h l pair ψ nt size loc d dim
  have odd : ringChar k ≠ 2 := by omega
  let A := E.displacedScalarPhase s h l pair
  let j := Algebra.ofId k (Alg k)
  have bound := (estimate k 0 (2+n) A ψ ((le_max_right ..).trans_lt good) odd
    (E.displacedScalarPhase_definedOver s h l pair) (bounded k f t E s h l pair size) nt k j 0).1
  have cutoff (i : ℕ) (hi : 2*f+2*d < i) : H.rank A ψ (extendVec j.toRingHom 0) i = 0 := by
    rw [show extendVec j.toRingHom (0 : Vec k 0) = 0 from Subsingleton.elim _ _,
      E.geometricRanks_displacedOriginal s h l pair ⟨b,size⟩ odd ι ψ base]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 2*f ≤ i by omega)
    have z := geometricPolynomialCompactModule_above_dimension _ (E.scalarSlicePolynomial h l 0)
      (E.displacedIncidence_constructible s h l pair ⟨b,size⟩) odd ι ψ dim (show 2*d<q by omega)
    have zero : IsZero (E.displacedOriginalCompactModule s h l pair ⟨b,size⟩ odd ι ψ (2*f+q)) :=
      z.of_iso ((E.displacedScalarCompactShift s h l pair ⟨b,size⟩ curves odd ι ψ nt loc).2 q).some
    have := ModuleCat.isZero_iff_subsingleton.mp zero
    exact finrank_zero_of_subsingleton
  have raw := bound (2*f+2*d) cutoff
  let q := residueSize k
  have pos : 0 < q := by dsimp [q,residueSize]; positivity
  let power : ℤ := if pair then -2 else -1
  have factor : ‖(Fintype.card k : ℂ)^power‖ = q^(power:ℝ) := by
    rw [norm_zpow,Real.rpow_intCast]
    simp [q,residueSize]
  rw [displacedSum,norm_mul,factor]
  calc
    _ ≤ q^(power:ℝ) * (C * q^(((2*f+2*d:ℕ):ℝ)/2)) := mul_le_mul_of_nonneg_left raw (Real.rpow_nonneg pos.le _)
    _ = _ := by
      rw [mul_left_comm,←Real.rpow_add pos]
      congr 2
      cases pair <;> simp [power] <;> ring

end DimensionGrowth.Endpoint
