/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityWeightCollision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySingleDegreeEndpoint
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticFieldTower
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound

/-! Detect any failure of the `Claim.nonsplitOrthogonality` arithmetic estimate on the ground-field
eigenvalues and weight multiplicities of the common arithmetic realization. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k]
variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => (((σ).withBettiGraphRanks ι).withGeometricRanks ι)
local notation "j₀" => Algebra.ofId k (Alg k)

/-- The selected ground-field eigenvalues compute every extension of a
nullary phase, including finite, affine, closed and constructible supports. -/
theorem nullaryTrace_groundPowers {a b : ℕ} (A : Phase k 0 a) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (desc : A.definedOver) (size : A.bounded b)
    {L : Type} [Field L] [Fintype L] [Algebra k L] (j : L →ₐ[k] Alg k) :
    extensionSum A j ψ 0 = alternatingRootPowers a (Module.finrank k L) ((σ).eigenvalues A ψ (j₀) 0) := by
  let trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  let e := Algebra.ofId k L
  have same : j.comp e = j₀ := AlgHom.ext j.commutes
  have zero : extendVec e.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim _ _
  refine (trace k 0 a A ψ odd desc ⟨b,size⟩ nt L j 0).2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have powers := arithmeticSeed_eigenvalues_overTower raw ι j e A ψ odd desc size nt (0 : Vec k 0)
    (Module.card_eq_pow_finrank (K:=k) (V:=L)) i
  rw [same,zero] at powers
  exact congrArg (fun S : Multiset ℂ ↦ (-1:ℂ)^i*S.sum) powers

variable {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
local notation "A" => E.originalScalarPhase h l pair

/-- On the actual original-field spectrum of an endpoint, at least one
excessive weight occurs with opposite cohomological signs at two distinct
roots having equal powers. The integer m is the splitting degree used in
the bound from the actual reduced compact rank cutoff. -/
theorem originalSplitGrowth_and_weightCollision (cx : ∃ b, complexity E.openSet b)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (u : ℕ)
    (cut : ∀ i > u, Module.finrank Coeff (E.reducedScalarCompactModule h l pair cx odd ι ψ i) = 0)
    (bad : ¬ E.HasProgressionTraceBound ψ h l pair u) :
    ∃ (m : ℕ) (C : ℝ), 0 < m ∧ 0 ≤ C ∧
      (∀ r > 0, ‖alternatingRootPowers (2+n) (m*r) ((σ).eigenvalues (A) ψ (j₀) 0)‖ ≤
        C*(residueSize k^((f:ℝ)+(u:ℝ)/2))^(m*r)) ∧
      splitWeightCollision (2+n) (2*f+u) m (residueSize k) ((σ).eigenvalues (A) ψ (j₀) 0) := by
  classical
  let trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  obtain ⟨m,C,hm,hc,grow⟩ := originalSplitGrowth_of_reducedCutoff ((σ).withBettiGraphRanks ι) ι trace
    E h l pair cx ψ odd nt u cut
  obtain ⟨b,mask⟩ := cx
  obtain ⟨B,sz⟩ := Endpoint.originalScalarPhase_bounded n b
  have size := sz k f t E h l pair mask
  have desc := E.originalScalarPhase_definedOver h l pair
  let s := (σ).eigenvalues (A) ψ (j₀) 0
  have tr {L : Type} [Field L] [Fintype L] [Algebra k L] (j : L →ₐ[k] Alg k) :
      extensionSum (A) j ψ 0 = alternatingRootPowers (2+n) (Module.finrank k L) s :=
    nullaryTrace_groundPowers raw ι (A) ψ odd nt desc size j
  have gr (r : ℕ) (hr : 0 < r) : ‖alternatingRootPowers (2+n) (m*r) s‖ ≤
      C*(residueSize k^((f:ℝ)+(u:ℝ)/2))^(m*r) := by
    obtain ⟨F,deg,estimate⟩ := grow r hr
    rw [←deg,←tr F.embedding,deg]
    exact estimate
  refine ⟨m,C,hm,hc,gr,?_⟩
  by_contra none
  apply bad
  let D := ∑ i ∈ Finset.range (2*(2+n)+1), (s i).card
  refine ⟨1,0,D,by decide,Nat.cast_nonneg _,fun r _ L _ _ _ _ j deg ↦ ?_⟩
  have rate : ((2*f+u:ℕ):ℝ)/2 = (f:ℝ)+(u:ℝ)/2 := by push_cast; ring
  have one : 1 < residueSize k := by dsimp only [residueSize]; exact_mod_cast Fintype.one_lt_card (α:=k)
  have weight := (trace k 0 (2+n) (A) ψ odd desc ⟨B,size⟩ nt k (j₀) 0).1
  rw [tr j,←deg,←rate]
  exact allRootTraces_of_noSplitWeightCollision (2+n) (2*f+u) m _ s one hm 1 C hc
    (fun i ↦ (weight i).2.1) (fun v hv ↦ rate.symm ▸ gr v hv) none _

/-- At each excessive weight, the original ground-field weight ranks in
all contributing cohomological degrees have the same parity. -/
def highOriginalWeightParity (D : EtaleData) (ψ : AddChar k ℂ) (u : ℕ) : Prop :=
  ∀ i ≤ 2*(2+n), ∀ j ≤ 2*(2+n), ∀ w : ℤ, ((2*f+u:ℕ):ℤ) < w →
    D.weightRank (A) ψ 0 i w ≠ 0 → D.weightRank (A) ψ 0 j w ≠ 0 → i%2=j%2

/-- The weight parity test applies to the arithmetic realization's own
weight multiplicities and allows arbitrarily many surviving high degrees. -/
theorem originalProgression_of_highWeightParity (cx : ∃ b, complexity E.openSet b)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (u : ℕ)
    (cut : ∀ i > u, Module.finrank Coeff (E.reducedScalarCompactModule h l pair cx odd ι ψ i) = 0)
    (parity : highOriginalWeightParity E h l pair (H) ψ u) : E.HasProgressionTraceBound ψ h l pair u := by
  by_contra bad
  obtain ⟨m,_,_,_,_,collision⟩ := originalSplitGrowth_and_weightCollision raw ι E h l pair cx ψ odd nt u cut bad
  apply noSplitWeightCollision_of_weightParity _ _ m _ _ _ collision
  obtain ⟨b,mask⟩ := cx
  obtain ⟨B,sz⟩ := Endpoint.originalScalarPhase_bounded n b
  let trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have data := (trace k 0 (2+n) (A) ψ odd (E.originalScalarPhase_definedOver h l pair)
    ⟨B,sz k f t E h l pair mask⟩ nt k (j₀) 0).1
  intro i hi j hj w hw ix jy
  have positive (d : ℕ) (root : ∃ α ∈ (σ).eigenvalues (A) ψ (j₀) 0 d, ‖α‖=(residueSize k)^((w:ℝ)/2)) :
      (H).weightRank (A) ψ 0 d w ≠ 0 := by
    obtain ⟨α,mem,abs⟩ := root
    have hit : α ∈ (((σ).eigenvalues (A) ψ (j₀) 0 d).filter (fun β ↦ ‖β‖=(residueSize k)^((w:ℝ)/2))) :=
      Multiset.mem_filter.mpr ⟨mem,abs⟩
    have zero : extendVec (j₀).toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim _ _
    rw [←zero,(data d).2.2.1 w]
    intro hzero
    change (((σ).eigenvalues (A) ψ (j₀) 0 d).filter (fun β ↦ ‖β‖=(residueSize k)^((w:ℝ)/2))).card = 0 at hzero
    simp only [Multiset.card_eq_zero.mp hzero,Multiset.notMem_zero] at hit
  exact parity i hi j hj w hw (positive i ix) (positive j jy)

end DimensionGrowth.EndpointOrthogonality
