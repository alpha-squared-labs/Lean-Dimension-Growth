/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalTopPhaseSaving
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneComponents
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistRegularPlaneTrace
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents

/-! Uniform square-root cancellation for a bounded polynomial with finite
geometric levels on an affine curve, including open subcurves. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RegularPencil
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem affineCurveFinitePhase_bound (n b d : ℕ) :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (S : Set (Vec (Alg k) n)) (P : Poly k n), complexity S b → P.totalDegree≤d →
      (polynomialPhase S P).definedOver → dimAtMost S 1 →
      (∀ a : Alg k,{x | x∈S ∧ eval x (geometric P)=a}.Finite) → ∀ ψ : AddChar k ℂ,ψ≠1 →
      ‖extensionSum (polynomialPhase S P) (Algebra.ofId k (Alg k)) ψ 0‖≤C*Real.sqrt (residueSize k) := by
  obtain ⟨B,size⟩ := geometricPolynomialPhase_bounded n b d
  obtain ⟨p,top⟩ := EndpointOrthogonality.polynomialPhase_topRank_component referenceEtaleSeed geometricCoefficientEmbedding n B d
  obtain ⟨M,q,estimate⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti B
  refine ⟨(M:ℝ)+1,max 2 (max p q),by positivity,?_⟩
  intro k _ _ high S P cx dg ds upper finite ψ nt
  have odd : ringChar k ≠ 2 := by omega
  have bounded := size k S (geometric P) cx ((Finset.sup_mono (support_map_subset _ _)).trans dg)
  let j := Algebra.ofId k (Alg k)
  have cut (i : ℕ) (hi : 1 < i) : referenceEtale.rank (polynomialPhase S P) ψ 0 i = 0 := by
    have above (e : ℕ) (small : dimAtMost S e) (lt : 2*e < i) : referenceEtale.rank (polynomialPhase S P) ψ 0 i=0 := by
      change (referenceEtaleSeed.withGeometricRanks geometricCoefficientEmbedding).rank (geometricPolynomialPhase S (geometric P)) ψ 0 i=0
      rw [geometricRanks_polynomial S (geometric P) ⟨b,cx⟩ referenceEtaleSeed odd geometricCoefficientEmbedding ψ i]
      have z := geometricPolynomialCompactModule_above_dimension S (geometric P) ⟨b,cx⟩ odd geometricCoefficientEmbedding ψ small lt
      have := ModuleCat.subsingleton_of_isZero z
      exact Module.finrank_zero_of_subsingleton
    rcases upper with empty | ⟨e,dim,le⟩
    · exact above 0 (Or.inl empty) (by omega)
    have lo : e≤1 := by exact_mod_cast le
    by_cases gt : 2*e < i
    · exact above e (dimAtMost_of_affineDim_le S dim.le) gt
    have one : e=1 := by omega
    have eq : i=2*e := by omega
    subst i
    by_contra nz
    obtain ⟨C,comp,constant⟩ := top k (by omega) S P ψ nt bounded ds dg e dim nz
    obtain ⟨a,full⟩ := (fullPhaseLevel_iff_component S (geometric P) dim (by omega)).2 ⟨C,comp,constant⟩
    have low := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (finite a))
    rw [full,one] at low
    norm_num at low
  have h := (estimate k 0 n (polynomialPhase S P) ψ (by omega) odd ds bounded nt k j 0).1 1
    (fun i gt ↦ by rw [show extendVec j.toRingHom (0 : Vec k 0)=0 from Subsingleton.elim ..]; exact cut i gt)
  rw [Nat.cast_one,←Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

theorem planeCurveFinitePhase_bound (b d : ℕ) :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (S : Set (Vec (Alg k) 2)) (P : Poly k 2), complexity S b → P.totalDegree≤d →
      (polynomialPhase S P).definedOver → dimAtMost S 1 →
      (∀ a : Alg k,{x | x∈S ∧ eval x (geometric P)=a}.Finite) → ∀ ψ : AddChar k ℂ,ψ≠1 →
      ‖extensionSum (polynomialPhase S P) (Algebra.ofId k (Alg k)) ψ 0‖≤C*Real.sqrt (residueSize k) :=
  affineCurveFinitePhase_bound 2 b d

end DimensionGrowth.RegularPencil
