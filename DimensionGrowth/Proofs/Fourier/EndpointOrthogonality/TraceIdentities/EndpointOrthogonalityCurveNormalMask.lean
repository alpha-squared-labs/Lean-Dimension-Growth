/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptOrthogonality
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveOpen
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointLocallyClosed

/-! Full `Claim.nonsplitOrthogonality` rank cutoffs for a bounded constructible normal mask whose
closure has dimension at most one, including reducible and empty masks. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
variable {K : Type} [Field K] {m : ℕ}

private theorem algebraic_finite {S : Set (Vec K m)} (finite : S.Finite) : algebraicSet S := by
  induction S, finite using Set.Finite.induction_on with
  | empty => simpa using algebraicOne (1 : Poly K m)
  | @insert x T hx _ ih =>
    have point : algebraicSet ({x} : Set (Vec K m)) := by
      apply Set.Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
      intro y hy
      apply Set.mem_singleton_iff.mpr
      funext j
      have eq := hy (X j - C (x j)) ((mem_vanishingIdeal_singleton_iff x _).mpr (by simp))
      simpa only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_eq_zero] using eq
    simpa only [Set.singleton_union] using algebraicUnion point ih

theorem locallyClosedMask_of_curve [IsAlgClosed K] {S : Set (Vec K m)} (size : ∃ b, complexity S b)
    (dim : affineDim S ≤ 1) : LocallyClosedMask S := by
  let Z := zeroLocus K (vanishingIdeal K S)
  have inside : S ⊆ Z := zeroLocus_vanishingIdeal_le S
  have closed : algebraicSet Z := Set.Subset.antisymm
    (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus (vanishingIdeal K S))) (zeroLocus_vanishingIdeal_le _)
  refine ⟨Z,Z \ S,closed,algebraic_finite (FourierConstructibleCurve.finite_boundary S size dim),?_⟩
  ext x
  simp only [Set.mem_sdiff]
  specialize inside (a := x)
  tauto

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- Complexity descends to the normal coordinates by the zero free-coordinate section. -/
theorem normalOpen_complexity_of_openSet {b : ℕ} (size : complexity E.openSet b) :
    ∃ d, complexity E.normalOpen d := by
  let J := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) f) (Vec (Alg k) t))
  have same : J ⁻¹' E.openSet = E.normalOpen := by
    ext y
    change E.frame.symm (0,y) ∈ E.openSet ↔ y ∈ E.normalOpen
    rw [E.open_eq,E.frame.apply_symm_apply]
  exact ⟨_,same ▸ complexity_linearPullback J size⟩

theorem openSet_locallyClosed_of_normalDimension {b : ℕ} (size : complexity E.openSet b)
    (dim : affineDim E.normalOpen ≤ 1) : LocallyClosedMask E.openSet := by
  obtain ⟨A,D,a,d,cut⟩ := locallyClosedMask_of_curve (E.normalOpen_complexity_of_openSet size) dim
  let N := (LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp E.frame.toLinearMap
  have pre {U : Set (Vec (Alg k) t)} (c : algebraicSet U) : algebraicSet (N ⁻¹' U) :=
    EndpointOrthogonality.algebraicPullback c N fun P ↦ ⟨linearPullback N P,fun x ↦ eval_linearPullback N x P⟩
  refine ⟨_,_,pre a,pre d,?_⟩
  exact (Set.ext E.open_eq).trans (congrArg (fun U ↦ N ⁻¹' U) cut)

end DimensionGrowth.Endpoint

namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier

/-- Single and paired sums have every normalized rank cutoff on bounded
constructible endpoint masks supported on a normal locus of dimension at most one. -/
theorem curveNormalNonsplitOrthogonality (base : EtaleData) (ι : Coeff →+* ℂ)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      affineDim E.normalOpen ≤ 1 → ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
        (∀ i > u, (base.withGeometricRanks ι).rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,estimate⟩ := locallyClosedNonsplitOrthogonality base ι curves trace betti b
  exact ⟨p,C,pos,fun k _ _ good n f t E arity size dim ↦
    estimate k good n f t E arity size (E.openSet_locallyClosed_of_normalDimension size dim)⟩

end DimensionGrowth.EndpointOrthogonality
