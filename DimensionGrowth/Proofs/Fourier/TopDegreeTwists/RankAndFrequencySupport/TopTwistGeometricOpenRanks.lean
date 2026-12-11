/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricOpenCurveStalk
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistParameterRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! The original open parameter curve of `Claim.topDegreeTwists`, expressed as a Fourier family
with no auxiliary parameters or outputs. All ranks in degrees at least two
vanish uniformly at its unique frequency. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.PlanePhaseCover
open EllipticArtinSchreier
variable {k : Type} [Field k]

theorem locus_dimension {K : Type} [Field K] [IsAlgClosed K] {G : Poly K 2}
    (irr : Irreducible G) (pt : (locus G).Nonempty) : affineDim (locus G) = 1 := by
  let I := Ideal.span {G}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have closure : affinePlaneZeros G = zeroLocus K I := by
    ext x
    simp [I,zeroLocus_span,affinePlaneZeros,aeval_eq_eval]
  have ideal : vanishingIdeal K (affinePlaneZeros G) = I := by
    rw [closure]
    exact (vanishingIdeal_zeroLocus_eq_radical _).trans prime.radical
  have inside : locus G ⊆ affinePlaneZeros G := fun _ h ↦ h.1
  have off : mask G ∉ I := by
    rw [←ideal]
    exact fun h ↦ pt.choose_spec.2 (h _ pt.choose_spec.1)
  have dense : vanishingIdeal K (locus G) = I := le_antisymm
    (vanishingIdeal_le_prime_of_open I prime (mask G) off _ (fun x hx nx ↦ ⟨closure.symm ▸ hx,nx⟩))
    (ideal ▸ vanishingIdeal_anti_mono inside)
  have cut : affineDim (locus G) + 1 = 2 := by
    rw [affineDim,dense]
    norm_cast
    simpa [I,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
      zero_add,Nat.card_fin] using affineHypersurface_dimension G irr.ne_zero irr.not_isUnit
  rcases dimAtMost_of_affineDim_le (locus G)
      ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2)) with empty | ⟨d,dim,_⟩
  · exact (pt.ne_empty empty).elim
  · rw [dim] at cut ⊢
    have h : d + 1 = 2 := by exact_mod_cast cut
    rw [show d = 1 by omega]
    rfl

def parameterTwists (P : Poly k 2) : Twists k 0 2 0 where
  domain _ := locus (geometric P)
  phase := X (Fin.last 1)
  outputs := Fin.elim0

theorem parameterTwists_family (P : Poly k 2) : (parameterTwists P).family = phase P := by
  simp only [parameterTwists,Twists.family,phase,polynomialPhase,geometricPolynomialPhase,Phase.mk.injEq]
  refine ⟨trivial,?_,?_⟩
  · funext z x
    simp only [geometric,map_X,eval_X,dot,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact Fin.append_right (front z) x (Fin.last 1)
  · funext z x
    simp [geometric]

theorem parameterTwists_size (d : ℕ) : ∃ b, ∀ (k : Type) [Field k] (P : Poly k 2),
    P.totalDegree ≤ d → (parameterTwists P).size b := by
  obtain ⟨b,h⟩ := phase_bounded d
  refine ⟨b,?_⟩
  intro k _ P deg
  have bound := h k P deg
  have n : 0+2 ≤ b := bound.1.1
  refine ⟨?_,fun i ↦ i.elim0,?_,?_,?_⟩
  · simp [parameterTwists]; omega
  · simp [parameterTwists]
  · rwa [parameterTwists_family]
  · rw [parameterTwists_family]; exact phase_definedOver P

theorem parameterTwists_noException (P : Poly k 2)
    (finite : planePhaseFinite (affinePlaneZeros (geometric P))) :
    (0 : Vec (Alg k) 0) ∉ (parameterTwists P).levelExceptions 1 0 := by
  change ¬∃ c,affineDim {x | x∈(parameterTwists P).family.domain _ ∧
    (parameterTwists P).family.value _ x=c} = _
  rw [parameterTwists_family]
  rintro ⟨c,dim⟩
  have small : {x : Vec (Alg k) 2 | x ∈ locus (geometric P) ∧ x (Fin.last 1) = c}.Finite :=
    (finite c).subset (fun _ hx ↦ ⟨hx.1.1,hx.2⟩)
  simp [phase,polynomialPhase,geometricPolynomialPhase,geometric] at dim
  have cap := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite small)
  change affineDim {x : Vec (Alg k) 2 | x ∈ locus (geometric P) ∧ x (Fin.last 1) = c} = 1 at dim
  rw [dim] at cap
  exact (by decide : ¬(1 : WithBot ℕ∞) ≤ 0) cap

theorem geometricOpenParameterRanks (E : EtaleData) (ι : Coeff →+* ℂ) :
    ParameterRanks (E.withGeometricOpenRanks ι) := by
  intro d
  obtain ⟨b,size⟩ := parameterTwists_size d
  obtain ⟨p₀,van⟩ := geometricOpenRanks_curveVanishing E ι b
  refine ⟨p₀,?_⟩
  intro k _ _ large P irr deg finite ψ nt i lo _
  by_cases empty : locus (geometric P) = ∅
  · exact geometricOpenRanks_empty E ι _ ψ 0 i empty
  have dim := locus_dimension irr (Set.ne_empty_iff_nonempty.mp empty)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have zero := van k large 0 2 0 (parameterTwists P) (size k P deg) rfl 0 0 dim
    (parameterTwists_noException P finite) ψ nt j
  have param : Fin.append (0 : Vec (Alg k) 0) (0 : Vec (Alg k) 0) = 0 := funext fun i ↦ Fin.elim0 i
  rwa [parameterTwists_family,param,Nat.add_comm j 2] at zero

/-- The plane-curve proof of `Claim.topDegreeTwists` uses the trace and uniform Betti bounds
for this same realization, with no additional Fourier input. -/
theorem topDegreeTwists_of_geometricOpenRanks (E : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (E.withGeometricOpenRanks ι))
    (betti : Claim.uniformBetti (E.withGeometricOpenRanks ι)) : Claim.topDegreeTwists :=
  topDegreeTwists_of_parameterRanks _ trace betti (geometricOpenParameterRanks E ι)

end DimensionGrowth.PlanePhaseCover
