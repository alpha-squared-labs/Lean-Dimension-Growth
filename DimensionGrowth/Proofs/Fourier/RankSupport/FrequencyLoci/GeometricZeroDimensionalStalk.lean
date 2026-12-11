/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricConstructibleTopSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! Positive compact ranks vanish on zero-dimensional untwisted polynomial
fibres in every residue characteristic. The chosen coordinate compactification
itself is finite over the geometric field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open FourierConstructibleCurve EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ}
local notation "κ" => Alg k

theorem fourierConstructibleCompactification_dominant {K : Type} [Field K]
    (I : Ideal (Poly K n)) (W : (Spec (.of (Poly K n ⧸ I))).Opens) :
    IsDominant (fourierConstructibleCompactification I W).j := by
  dsimp only [fourierConstructibleCompactification]
  exact inferInstanceAs (IsDominant (Scheme.Hom.toImage _))

theorem fourierConstructibleCompactification_finite {K : Type} [Field K] (I : Ideal (Poly K n))
    (W : (Spec (.of (Poly K n ⧸ I))).Opens) (dim : ringKrullDim (Poly K n ⧸ I) ≤ 0) :
    IsFinite (fourierConstructibleCompactification I W).p := by
  let C := fourierConstructibleCompactification I W
  have : IsDominant C.j := fourierConstructibleCompactification_dominant I W
  have bound := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K C.p C.j C.j.denseRange).trans
    (W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le dim))
  have : IsLocallyNoetherian C.Xbar := LocallyOfFiniteType.isLocallyNoetherian C.p
  have : IsLocallyArtinian C.Xbar := .of_topologicalKrullDim_le_zero bound
  have : LocallyQuasiFinite C.p := locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
    fun _ ↦ isDiscrete_iff_discreteTopology.mpr inferInstance
  exact IsFinite.of_locallyQuasiFinite C.p

theorem OpenPhaseModel.zeroDimensional_compactModule {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
    (M : OpenPhaseModel S v) (dim : affineDim S ≤ 0) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    IsZero (M.compactModule ι ψ (d+1)) := by
  let C := fourierConstructibleCompactification (vanishingIdeal (κ) S) M.locus
  have : IsFinite C.p := fourierConstructibleCompactification_finite _ _ dim
  let x := M.inhabitedDomain.choose
  let : Nontrivial (fourierComponentRing S) :=
    (evaluation S ⟨x,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  apply (ModuleCat.extendScalars _).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (fourierOpenAdicDiagram (k := k) M.phase M.locus.ι C.j (d+1)).isZero_iff.mpr
  intro t
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact finiteGeometricSections_positiveCohomology (κ) C.p _ d

/-- On every zero-dimensional original fibre this includes all frequencies
and all characters, including the trivial character. -/
theorem Twists.geometricRanks_zeroDimensional (T : Twists k p n m) (size : T.size b)
    (z : Vec (Alg k) p) (w : Vec (Alg k) m) (small : affineDim (T.domain z) ≤ 0)
    (unit : T.unit = 1) (E : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) (d+1) = 0 := by
  let S := T.domain z
  let B := T.frozenPolynomialPhase z w
  have low : affineDim S ≤ 1 := small.trans (by decide)
  have freeze := (geometricRanks_fibre E ι k (p+m) n T.family ψ (Fin.append z w) (d+1)).trans
    (congrArg (fun F : Phase k 0 n ↦ (E.withGeometricRanks ι).rank F ψ 0 (d+1))
      (T.family_geometricFibre_eq_frozen z w))
  refine freeze.trans ((geometricRanks_low E ι B ψ 0 (d+1) low).trans ?_)
  by_cases empty : S = ∅
  · exact geometricOpenRanks_empty E ι B ψ 0 (d+1) empty
  have cx : ∃ c, complexity S c := ⟨b,T.baseFibre_complexity size z⟩
  let M : OpenPhaseModel S (fun x ↦ eval x (T.phasePolynomial z w)) := {
    inhabitedDomain := Set.ne_empty_iff_nonempty.mp empty
    locus := domainOpen S cx low
    membership := affinePoint_mem S cx low
    phase := Ideal.Quotient.mk _ (T.phasePolynomial z w)
    evaluation_eq := fun _ _ ↦ rfl }
  have units (x) (_ : x ∈ S) : B.unit 0 x = 1 := by simp [B,frozenPolynomialPhase,unit,geometric]
  have := ModuleCat.isZero_iff_subsingleton.mp (M.zeroDimensional_compactModule small ι ψ d)
  exact (geometricOpenRanks_eq E ι B ψ 0 (d+1) units M).trans finrank_zero_of_subsingleton

end DimensionGrowth
