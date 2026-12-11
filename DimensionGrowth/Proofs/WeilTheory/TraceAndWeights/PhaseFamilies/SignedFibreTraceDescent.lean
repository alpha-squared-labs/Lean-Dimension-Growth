/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalWeightCollision
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceComparisons
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityWeightCollision

/-! Descent of a signed trace bound on multiples of one extension degree.
Only degree v+1 can contribute above weight v under the given cutoff. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open EndpointOrthogonality Deligne EllipticArtinSchreier

/-- A split-field growth estimate for a bounded nullary phase with its
actual Kummer unit gives the same exponent over every finite extension. -/
theorem signedFibre_allTraces_of_splitGrowth {k : Type} [Field k] [Fintype k] {n b : ℕ}
    (A : Phase k 0 n) (ψ : AddChar k ℂ) (odd : ringChar k≠2) (nt : ψ≠1)
    (desc : A.definedOver) (size : A.bounded b)
    (v : ℕ) (cut : ∀ i>v+1,referenceEtale.rank A ψ 0 i=0)
    (m : ℕ) (hm : 0 < m) (N : ℕ) (C : ℝ) (hc : 0≤C)
    (growth : ∀ r≥N,∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L)
      (j : L →ₐ[k] Alg k),Module.finrank k L=m*r ∧
      ‖extensionSum A j ψ 0‖≤C*(residueSize k^((v:ℝ)/2))^(m*r))
    {L : Type} [Field L] [Fintype L] [Algebra k L] (j : L →ₐ[k] Alg k) :
    ‖extensionSum A j ψ 0‖≤(∑ i∈Finset.range (2*n+1),referenceEtale.rank A ψ 0 i : ℕ)*
      (residueSize k^((v:ℝ)/2))^Module.finrank k L := by
  let raw := referenceEtaleGraphSeed
  let ι := geometricCoefficientEmbedding
  let D := withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
  let s := D.eigenvalues A ψ (Algebra.ofId k (Alg k)) 0
  have powers {E : Type} [Field E] [Fintype E] [Algebra k E] (u : E →ₐ[k] Alg k) :
      extensionSum A u ψ 0=alternatingRootPowers n (Module.finrank k E) s :=
    nullaryTrace_groundPowers raw ι A ψ odd nt desc size u
  have trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have spec := (trace k 0 n A ψ odd desc ⟨b,size⟩ nt k (Algebra.ofId k (Alg k)) 0).1
  have zero : extendVec (Algebra.ofId k (Alg k)).toRingHom (0 : Vec k 0)=0 := Subsingleton.elim _ _
  have cards (i : ℕ) : (s i).card=referenceEtale.rank A ψ 0 i := by
    rw [←zero]
    exact (spec i).1
  have bound (r : ℕ) (h : N≤r) :
      ‖alternatingRootPowers n (m*r) s‖≤C*(residueSize k^((v:ℝ)/2))^(m*r) := by
    obtain ⟨E,_,_,_,u,degree,estimate⟩ := growth r h
    rwa [powers u,degree] at estimate
  have none : ¬splitWeightCollision n v m (residueSize k) s := by
    rintro ⟨i,_,j,_,w,above,wi,wj,opp,a,ha,e,he,_⟩
    have index (d : ℕ) (low : w≤(d:ℤ)) (x : ℂ) (mem : x∈s d) : d=v+1 := by
      by_contra different
      have empty := Multiset.card_eq_zero.mp ((cards d).trans (cut d (by omega)))
      simp only [empty,Multiset.notMem_zero] at mem
    exact opp (congrArg (·%2) ((index i wi a ha).trans (index j wj e he).symm))
  have one : 1 < residueSize k := by unfold residueSize;exact_mod_cast Fintype.one_lt_card (α:=k)
  have estimate := allRootTraces_of_noSplitWeightCollision n v m _ s one hm N C hc
    (fun i ↦ (spec i).2.1) bound none (Module.finrank k L)
  simpa only [powers j,cards] using estimate

/-- A two-dimensional signed polynomial family satisfies the degree cutoff
needed to descend the exponent 3/2, also on finite or empty supports. -/
theorem signedSurface_allTraces_of_splitGrowth {k : Type} [Field k] [Fintype k] {n b : ℕ}
    (T : Twists k 0 n 0) (size : T.size b) (dim : affineDim (T.domain 0)≤2)
    (ψ : AddChar k ℂ) (odd : ringChar k≠2) (nt : ψ≠1)
    (m : ℕ) (hm : 0 < m) (N : ℕ) (C : ℝ) (hc : 0≤C)
    (growth : ∀ r≥N,∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L)
      (j : L →ₐ[k] Alg k),Module.finrank k L=m*r ∧
      ‖extensionSum T.family j ψ 0‖≤C*(residueSize k^(3/2:ℝ))^(m*r))
    {L : Type} [Field L] [Fintype L] [Algebra k L] (j : L →ₐ[k] Alg k) :
    ‖extensionSum T.family j ψ 0‖≤(∑ i∈Finset.range (2*n+1),referenceEtale.rank T.family ψ 0 i : ℕ)*
      (residueSize k^(3/2:ℝ))^Module.finrank k L := by
  apply signedFibre_allTraces_of_splitGrowth T.family ψ odd nt size.2.2.2.2 size.2.2.2.1 3 _ m hm N C hc growth
  intro i high
  have van := T.referenceEtale_rank_above_dimension (e:=2) size 0 0 odd ψ dim high
  rwa [show Fin.append (0 : Vec (Alg k) 0) (0 : Vec (Alg k) 0)=0 from funext fun i ↦ Fin.elim0 i] at van

end DimensionGrowth
