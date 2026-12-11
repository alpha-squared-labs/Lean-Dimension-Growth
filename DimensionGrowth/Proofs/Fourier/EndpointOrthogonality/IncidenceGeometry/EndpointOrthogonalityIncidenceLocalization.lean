/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructiblePairEstimate
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructiblePairEstimate

/-! At a fixed displacement and frequency the normalized sum depends on
the mask only through its intersection with the free-coefficient zero locus. -/
public noncomputable section
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
local notation "Ω" => Alg k

omit [Fintype k] in
private theorem displacedIncidence_iff (s h l : Vec k n) (pair : Bool) (z : Vec Ω (t+2)) :
    z ∈ E.displacedIncidence s h l pair ↔
      scalars pair (front (E.scalarZeroSection z) 0) (front (E.scalarZeroSection z) 1) ∧
      back (E.scalarZeroSection z) ∈ E.effectiveMask s pair ∧ E.freeCoefficient h l z = 0 := and_assoc

/-- Two bounded constructible masks on the same geometric frame give exactly
the same ground-field sum if their reduced incidence domains agree at this
displacement and frequency. No uniform Betti estimate is required. -/
theorem original_eq_of_same_reduced_incidence (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (h l : Vec k n) (pair : Bool) (S : Set (Vec Ω n))
    (stable : ∀ (σ : Ω ≃ₐ[k] Ω) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S)
    (cx : ∃ b, complexity E.openSet b) (cy : ∃ b, complexity S b)
    (same : ((E.withPeriodicMask S stable period).reduced h l pair).domain 0 = (E.reduced h l pair).domain 0) :
    E.original ψ h l pair = (E.withPeriodicMask S stable period).original ψ h l pair := by
  classical
  let T := E.withPeriodicMask S stable period
  let A := E.effectiveMask h pair
  let B := T.effectiveMask h pair
  let x (z : Vec Ω (t+2)) := back (E.scalarZeroSection z)
  let sc (z : Vec Ω (t+2)) := scalars pair (front (E.scalarZeroSection z) 0) (front (E.scalarZeroSection z) 1)
  have loc (z) (valid : sc z) (flat : E.freeCoefficient h l z = 0) : x z ∈ A ↔ x z ∈ B := by
    have eq := Set.ext_iff.mp same z
    rw [←T.displacedIncidence_self,←E.displacedIncidence_self,T.displacedIncidence_iff,E.displacedIncidence_iff] at eq
    change (sc z ∧ x z ∈ B ∧ E.freeCoefficient h l z = 0) ↔ (sc z ∧ x z ∈ A ∧ E.freeCoefficient h l z = 0) at eq
    simpa only [valid,flat,and_true,true_and] using eq.symm
  let sumOn (U : Set (Vec Ω n)) := ∑ y, (physicalPullback U).indicator (E.scalarSummand ψ h l pair) y
  have cancel (U V : Set (Vec Ω n)) (bu bv : ℕ) (cu : complexity U bu) (cv : complexity V bv)
      (su : ∀ (σ : Ω ≃ₐ[k] Ω) y, extendVec σ.toRingHom y ∈ U ↔ y ∈ U)
      (sv : ∀ (σ : Ω ≃ₐ[k] Ω) y, extendVec σ.toRingHom y ∈ V ↔ y ∈ V)
      (pu : ∀ w ∈ endpointGaloisHull E, ∀ y, y+w ∈ U ↔ y ∈ U)
      (pv : ∀ w ∈ endpointGaloisHull E, ∀ y, y+w ∈ V ↔ y ∈ V)
      (covers : ∀ z, sc z → E.freeCoefficient h l z = 0 → x z ∈ U → x z ∈ V) : sumOn (U \ V) = 0 := by
    let D := E.withPeriodicMask (U \ V)
      (fun σ y ↦ and_congr (su σ y) (not_congr (sv σ y)))
      (fun w hw y ↦ and_congr (pu w hw y) (not_congr (pv w hw y)))
    obtain ⟨b,compl⟩ := constructibleComplement_bound n bv
    have size : ∃ d, complexity D.openSet d := ⟨_,cu.inter (compl Ω V cv)⟩
    have empty : ¬ (D.displacedIncidence 0 h l pair).Nonempty := by
      rintro ⟨z,hz⟩
      have v := (D.displacedIncidence_iff 0 h l pair z).mp hz
      rw [effectiveMask_zero] at v
      exact v.2.1.2 (covers z v.1 v.2.2 v.2.1.1)
    have zero := D.displacedSum_zero_of_empty_constructible base ι curves trace odd ψ nt 0 h l pair size empty
    rwa [displacedSum_eq_indicator,effectiveMask_zero] at zero
  obtain ⟨a,ca⟩ := cx
  obtain ⟨b,cb⟩ := cy
  have sa := E.effectiveMask_stable h pair
  have sb := T.effectiveMask_stable h pair
  have pa := E.effectiveMask_period h pair
  have pb := T.effectiveMask_period h pair
  have ca' := E.effectiveMask_size h pair ca
  have cb' := T.effectiveMask_size h pair cb
  have ab := cancel A B _ _ ca' cb' sa sb pa pb (fun z v d ↦ (loc z v d).mp)
  have ba := cancel B A _ _ cb' ca' sb sa pb pa (fun z v d ↦ (loc z v d).mpr)
  have partition (U V : Set (Vec Ω n)) : sumOn U = sumOn (U ∩ V) + sumOn (U \ V) := by
    dsimp only [sumOn]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    let u := back (m := 2) (extendVec (algebraMap k Ω) y)
    by_cases hu : u ∈ U <;> by_cases hv : u ∈ V <;>
      simp [physicalPullback,Set.indicator,u] at hu hv ⊢ <;> simp_all
  rw [←E.displacedSum_self,←T.displacedSum_self,displacedSum_eq_indicator,displacedSum_eq_indicator]
  change sumOn A = sumOn B
  calc
    _ = sumOn (A ∩ B) := by rw [partition A B,ab,add_zero]
    _ = sumOn B := by rw [partition B A,ba,add_zero,Set.inter_comm]

end DimensionGrowth.Endpoint

namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier

/-- A replacement whose scalar zero section is locally closed at this displacement
suffices for the complete rank cutoff on the original mask. -/
theorem nonsplitOrthogonality_of_section_replacement (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → (∃ c, complexity E.openSet c) →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
      ∀ (S : Set (Vec (Alg k) n))
        (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
        (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S),
        complexity S b →
        LocallyClosedMask ((E.withPeriodicMask S stable period).scalarZeroSection ⁻¹'
          (E.withPeriodicMask S stable period).originalScalarDomain h pair) →
        ((E.withPeriodicMask S stable period).reduced h l pair).domain 0 = (E.reduced h l pair).domain 0 →
        (∀ i > u, (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,bound⟩ := sectionNonsplitOrthogonality base ι curves trace betti b
  refine ⟨max p 2,C,pos,?_⟩
  intro k _ _ good n f t E arity size ψ h l pair u nt S stable period cx loc same cutoff
  let T := E.withPeriodicMask S stable period
  have phase : T.reduced h l pair = E.reduced h l pair :=
    (T.reduced_eq_scalarPolynomial h l pair).trans
      ((congrArg (fun U ↦ geometricPolynomialPhase (k := k) U (E.scalarSlicePolynomial h l 0)) same).trans
        (E.reduced_eq_scalarPolynomial h l pair).symm)
  rw [E.original_eq_of_same_reduced_incidence base ι curves trace (by omega) ψ nt h l pair S stable period
    size ⟨b,cx⟩ same]
  exact bound k (lt_of_le_of_lt (le_max_left ..) good) n f t T arity cx ψ h l pair u nt loc
    (fun i hi ↦ phase ▸ cutoff i hi)

/-- Every rank cutoff transfers from a bounded locally closed replacement mask
that has the same reduced incidence domain at the specified displacement
and frequency. The replacement may depend on both. -/
theorem nonsplitOrthogonality_of_incidence_replacement (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → (∃ c, complexity E.openSet c) →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
      ∀ (S : Set (Vec (Alg k) n))
        (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
        (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S),
        complexity S b → LocallyClosedMask S →
        ((E.withPeriodicMask S stable period).reduced h l pair).domain 0 = (E.reduced h l pair).domain 0 →
        (∀ i > u, (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,bound⟩ := nonsplitOrthogonality_of_section_replacement base ι curves trace betti b
  refine ⟨p,C,pos,?_⟩
  intro k _ _ good n f t E arity size ψ h l pair u nt S stable period cx loc
  exact bound k good n f t E arity size ψ h l pair u nt S stable period cx
    ((E.withPeriodicMask S stable period).scalarSection_locallyClosed h pair loc)

end DimensionGrowth.EndpointOrthogonality
