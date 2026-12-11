/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityFixedCellEndpointBounds
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportComplexity
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound

/-! The one-degree saving on the original `Claim.nonsplitOrthogonality` scalar mask when its
polynomial is nonconstant on each maximal-dimensional geometric component. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def coordinateFamily {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly k n) : Twists k 0 n n where
  domain _ := S
  phase := rename (Fin.natAdd 0) P
  outputs i := X (i.natAdd 0)

private theorem coordinatePhase {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly k n) (z : Vec (Alg k) 0) (x : Vec (Alg k) n) :
    eval (Fin.append z x) (geometric (coordinateFamily S P).phase) = eval x (geometric P) := by
  change eval _ (map _ (rename _ P)) = _
  rw [map_rename,eval_rename]
  exact congrArg (fun y ↦ eval y (geometric P)) (funext (Fin.append_right z x))

private theorem coordinateValue {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly k n) (z : Vec (Alg k) 0) (x : Vec (Alg k) n) :
    (coordinateFamily S P).D z x = x := by
  funext i
  change eval _ (map _ (X _)) = _
  rw [map_X,eval_X,Fin.append_right]

/-- The top compact rank of a bounded nullary polynomial phase can occur
only if the original polynomial is constant on a top component of its mask.
The characteristic threshold depends only on arity, complexity and degree. -/
theorem polynomialPhase_topRank_component (seed : EtaleData) (ι : Coeff →+* ℂ) (n b d : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ), ψ ≠ 1 →
      (polynomialPhase S P).bounded b → (polynomialPhase S P).definedOver → P.totalDegree ≤ d →
      ∀ e : ℕ, affineDim S = e → (seed.withGeometricRanks ι).rank (polynomialPhase S P) ψ 0 (2*e) ≠ 0 →
      ∃ C, topComponent S C e ∧ ∀ x ∈ C, ∀ y ∈ C, eval x (geometric P) = eval y (geometric P) := by
  obtain ⟨B,models⟩ := polynomialTwists_size 0 n n b (max d 1)
  obtain ⟨p₀,top⟩ := geometricRanks_untwistedTopComponents seed ι B
  refine ⟨p₀,?_⟩
  intro k _ _ high S P ψ nt bound descent deg e dim pos
  let T := coordinateFamily S P
  let z : Vec (Alg k) 0 := 0
  let w : Vec (Alg k) n := 0
  have size : T.size B := models k T rfl bound.1 ((totalDegree_rename_le ..).trans (deg.trans (le_max_left ..)))
    (fun i ↦ (totalDegree_X ..).le.trans (le_max_right ..))
    (fun σ _ x ↦ (descent σ 0 x).1)
  have finite : T.finiteFibres := by
    intro a y
    apply (Set.finite_singleton y).subset
    exact fun x hx ↦ (coordinateValue S P a x) ▸ hx.2
  have frozen : T.family.geometricFibre (Fin.append z w) = polynomialPhase S P := by
    change Phase.mk _ _ _ = Phase.mk _ _ _
    rw [Phase.mk.injEq]
    refine ⟨rfl,?_,?_⟩
    · funext v x
      change eval _ (geometric T.phase) + dot (back (Fin.append z w)) _ = _
      rw [show back (Fin.append z w) = w from funext (Fin.append_right z w)]
      simp only [w,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      exact coordinatePhase S P _ x
    · funext v x
      exact (show eval _ (map _ (1 : Poly k (0+n))) = 1 by rw [map_one,map_one])
  have nonzero : (seed.withGeometricRanks ι).rank T.family ψ (Fin.append z w) (2*e) ≠ 0 := by
    rwa [geometricRanks_fibre seed ι k _ _ T.family ψ (Fin.append z w),frozen]
  obtain ⟨C,comp,h⟩ := top k high 0 n n T ψ nt size (fun _ ↦ rfl) finite z e dim w nonzero
  refine ⟨C,comp,fun x hx y hy ↦ ?_⟩
  have con := h x hx y hy
  simpa only [T,w,coordinatePhase,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] using con

/-- At the first degree above the requested trace rate, a nonconstant
polynomial on all top components saves one cohomological degree. -/
theorem polynomialProgression_of_nonconstantTop (seed : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (seed.withGeometricRanks ι)) (n b d : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) (e r : ℕ),
      (∃ c, complexity S c) → (polynomialPhase S P).bounded b → (polynomialPhase S P).definedOver →
      P.totalDegree ≤ d → ψ ≠ 1 → affineDim S = e → 2*e ≤ r+1 →
      (∀ C, topComponent S C e → ∃ x ∈ C, ∃ y ∈ C, eval x (geometric P) ≠ eval y (geometric P)) →
      PolynomialProgressionBound S P ψ (residueSize k ^ ((r:ℝ)/2)) := by
  obtain ⟨p,top⟩ := polynomialPhase_topRank_component seed ι n b d
  refine ⟨max p 2,?_⟩
  intro k _ _ high S P ψ e r cx size ds deg nt dim cutoff varies
  have odd : ringChar k ≠ 2 := by omega
  apply polynomialProgressionBound_of_rank (seed.withGeometricRanks ι) trace S P ψ odd nt ds ⟨b,size⟩ r
  intro i above
  rcases eq_or_lt_of_le (show 2*e ≤ i by omega) with eq | gt
  · subst i
    by_contra pos
    obtain ⟨C,component,const⟩ := top k (by omega) S P ψ nt size ds deg e dim pos
    obtain ⟨x,hx,y,hy,ne⟩ := varies C component
    exact ne (const x hx y hy)
  · change (seed.withGeometricRanks ι).rank (geometricPolynomialPhase S (geometric P)) ψ 0 i = 0
    rw [geometricRanks_polynomial S (geometric P) cx seed odd ι ψ i]
    have z := geometricPolynomialCompactModule_above_dimension S (geometric P) cx odd ι ψ
      (dimAtMost_of_affineDim_le S dim.le) gt
    have := ModuleCat.subsingleton_of_isZero z
    exact Module.finrank_zero_of_subsingleton

/-- At the borderline 2 dim S = 2f+u+1, a nonconstant original scalar
polynomial on every top component gives the required progression estimate.
Both masks and all extension traces remain those of the given endpoint. -/
theorem originalProgression_of_nonconstantTop (seed : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (seed.withGeometricRanks ι)) (n b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (f t : ℕ) (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ) (u e : ℕ),
      complexity E.openSet b → ψ ≠ 1 → affineDim (E.originalScalarDomain h pair) = e →
      2*e ≤ 2*f+u+1 →
      (∀ C, topComponent (E.originalScalarDomain h pair) C e →
        ∃ x ∈ C, ∃ y ∈ C, eval x (geometric (E.originalScalarPolynomial h l)) ≠
          eval y (geometric (E.originalScalarPolynomial h l))) →
      E.HasProgressionTraceBound ψ h l pair u := by
  obtain ⟨B,size⟩ := Endpoint.originalScalarPhase_bounded n b
  obtain ⟨p,top⟩ := polynomialProgression_of_nonconstantTop seed ι trace (2+n) B 4
  refine ⟨p,?_⟩
  intro k _ _ high f t E h l pair ψ u e mask nt dim degree varies
  let S := E.originalScalarDomain h pair
  let P := E.originalScalarPolynomial h l
  have deg : P.totalDegree ≤ 4 := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
      using E.originalScalarPolynomial_degree h l
  have hbound := top k high S P ψ e (2*f+u) (E.scalarDomain_constructible h pair ⟨b,mask⟩)
    (size k f t E h l pair mask) (E.originalScalarPhase_definedOver h l pair) deg nt dim degree varies
  have rate : ((2*f+u : ℕ):ℝ)/2 = (f:ℝ)+(u:ℝ)/2 := by push_cast; ring
  obtain ⟨m,N,D,pos,nn,bound⟩ := hbound
  refine ⟨m,N,D,pos,nn,?_⟩
  intro v hv L _ _ _ _ j r
  change ‖extensionSum (polynomialPhase S P) j ψ 0‖ ≤ _
  simpa only [rate] using bound v hv L j r

end DimensionGrowth.EndpointOrthogonality
