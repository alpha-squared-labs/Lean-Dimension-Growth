/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteEtaleProjection
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportComplexity

/-! The sharper support bound on a twisted top stalk follows from the
untwisted result on the geometric square-root cover. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem codim_of_subset {K : Type} [Field K] {m a : ℕ} {S U : Set (Vec K m)}
    (incl : S ⊆ U) (bound : codimAtLeast U a) : codimAtLeast S a := by
  rcases bound with empty | ⟨le,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ incl))
  · exact Or.inr ⟨le,(affineDim_mono incl).trans dim⟩

/-- The joint complexity bound does not enter either of the fibrewise
codimension estimates, including for a nontrivial quadratic twist. -/
theorem geometricRanks_twistedDegreeBounds (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b →
      T.finiteFibres → ∀ z (e i : ℕ), affineDim (T.domain z) = e →
      let S := {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i ≠ 0}
      codimAtLeast S (i-e) ∧ (i=2*e → ∀ a : ℕ, (∀ C, topComponent (T.domain z) C e →
        a ≤ finrank (Alg k) (outputDirections (T.D z) C)) → codimAtLeast S a) := by
  obtain ⟨B,sizes⟩ := Twists.kummerCover_sizes b
  obtain ⟨p₁,ordinary⟩ := geometricRanks_untwistedDegreeBounds base ι B
  refine ⟨max 2 p₁,?_⟩
  intro k _ _ good p n m T ψ nt sz fib z e i dim S
  have odd : ringChar k ≠ 2 := by omega
  have co := T.weightedDomain_rankCodimension sz z base ι ψ odd nt fib e i dim
  refine ⟨co,?_⟩
  rintro rfl a span
  by_cases small : a ≤ e
  · rcases co with empty | ⟨le,upper⟩
    · exact Or.inl empty
    · exact Or.inr ⟨by omega,upper.trans (by exact_mod_cast (show m-(2*e-e) ≤ m-a by omega))⟩
  have wide C (h : topComponent (T.domain z) C e) : e < finrank (Alg k) (outputDirections (T.D z) C) :=
    lt_of_lt_of_le (by omega) (span C h)
  have pos := positive_dim_of_strict_outputSpan dim wide
  rcases geometricRanks_kummerTopAlternatives base ι (kummerTopCompactComparison ι)
      k p n m T ψ odd nt ⟨b,sz⟩ fib z e pos dim wide with incl | incl
  · apply codim_of_subset incl
    exact (ordinary k (by omega) p n m T.withoutKummer ψ nt (sizes k p n m T sz).1 rfl fib z e _ dim).2 rfl a span
  · apply codim_of_subset incl
    apply (ordinary k (by omega) p (n+1) m T.kummerCover ψ nt (sizes k p n m T sz).2 rfl
      (T.kummerCover_finiteFibres fib) z e _ ((T.kummerCover_dimension sz z).trans dim)).2 rfl a
    intro C top
    obtain ⟨V,hV,le⟩ := T.kummerCover_topComponent sz z dim C top
    exact (span V hV).trans (Submodule.finrank_mono le)

/-- Quantitative complexity of the actual nonzero twisted stalk locus
over the original joint parameter and frequency coordinates. -/
@[expose] def twistedJointRankComplexity (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ D p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b →
    T.finiteFibres → ∀ e i : ℕ,
    complexity (joint fun z ↦ {w | affineDim (T.domain z)=e ∧ H.rank T.family ψ (Fin.append z w) i≠0}) D

theorem geometricRanks_quadraticTwistSupport_iff_jointComplexity (base : EtaleData) (ι : Coeff →+* ℂ) :
    Claim.quadraticTwistSupport (base.withGeometricRanks ι) ↔ twistedJointRankComplexity (base.withGeometricRanks ι) := by
  constructor
  · intro support b
    obtain ⟨D,p₀,rows⟩ := support b
    exact ⟨D,p₀,fun k _ _ large p n m T ψ nt sz fib e i ↦
      (rows k large p n m T ψ nt sz (by simp) fib e i).1⟩
  · intro comp b
    obtain ⟨D,p₀,cx⟩ := comp b
    obtain ⟨p₁,bounds⟩ := geometricRanks_twistedDegreeBounds base ι b
    exact ⟨D,max p₀ p₁,fun k _ _ large p n m T ψ nt sz _ fib e i ↦
      ⟨cx k (by omega) p n m T ψ nt sz fib e i,
       fun z dim ↦ bounds k (by omega) p n m T ψ nt sz fib z e i dim⟩⟩

end DimensionGrowth
