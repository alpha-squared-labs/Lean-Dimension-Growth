/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedGenericRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedPrimeBudget
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSameOpenPrimeBox
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AdmissibleOpenPolynomial

/-! Passing both projected conic alternatives through the Fourier estimates
on the same original marked residue, chosen before the character. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

/-- Geometric strata for the remaining projection from the radical of the
quadric. The bound is uniform in the original residue and the cubic. -/
@[expose] def RuledMarkedStrata : Prop :=
  ∀ n b : ℕ, ∃ s p : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],
    p<ringChar k → ∀ (F : Poly k n) (D : MarkedResidue F b),
      ¬(endpointNormalForms D.endpoint D.independent).genericallyFinite →
      RetainedStrata D.endpoint D.independent s

@[expose] def MarkedResidue.quarter {k : Type} [Field k] {n b : ℕ} {F : Poly k n}
    (D : MarkedResidue F b) : QuarterScaleResidue F b :=
  ⟨D.endpoint,D.quotient,D.onto,D.effective_eq,D.equation,_,D.admissible⟩

private theorem enlargeStrata {k : Type} [Field k] {n s t : ℕ} {E : Endpoint k n 4 4}
    {ind : LinearIndependent (Alg k) E.H} (h : RetainedStrata E ind s) (bound : s≤t) :
    RetainedStrata E ind t := by
  obtain ⟨V,W,U,cV,cW,cU,dV,dW,dU,g⟩ := h
  exact ⟨V,W,U,cV.enlarge bound,cW.enlarge bound,cU.enlarge bound,dV,dW,dU,g⟩

/-- The common two-endpoint Fourier rows include arbitrary original
frequency, every nontrivial additive character and the original zero endpoints. -/
theorem markedQuarterRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (ruled : RuledMarkedStrata) (n b : ℕ) :
    QuarterScaleMarkedRows n (fun _ _ F ↦ residualFamily F) (fun _ _ F s ↦ MarkedResidue F s)
      (fun D ↦ D.quarter) b := by
  obtain ⟨c,boundary⟩ := projectedBoundaryRanks base ι b
  obtain ⟨r,ordinary⟩ := genericRetainedGeometry 8 b
  obtain ⟨s,p₁,special⟩ := ruled n b
  obtain ⟨a,p,C,pos,_,rows⟩ := originalRows_of_retainedStrata base ι orth fourier b c (max r s)
  refine ⟨a,max 2 (max p₁ p),C,finiteSupportTable originalRow,pos,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp ha
    exact originalRow_quarter i
  intro k _ _ F D high _ ψ nt
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨e,N,onto,live,out,plane,off⟩ := D.projectedFrame
  have size := D.admissible.1
  have geom : RetainedStrata D.endpoint D.independent (max r s) := by
    by_cases generic : (endpointNormalForms D.endpoint D.independent).genericallyFinite
    · exact enlargeStrata (ordinary k D.endpoint D.independent e D.plane D.conic N D.symmetric
        ((by decide : 1≤2).trans D.rank) D.injective D.restriction onto live out plane off size generic) (le_max_left ..)
    · exact enlargeStrata (special k (by omega) F D generic) (le_max_right ..)
  obtain ⟨S,T,cs,ct,ds,dt,rank⟩ := boundary k odd D.endpoint D.independent e D.plane D.conic N
    onto out plane off size
  exact rows k (by omega) D.endpoint D.independent size (admissibleOpen_complement_algebraic D.admissible)
    geom S T cs ds ct dt ψ nt (rank ψ)

end DimensionGrowth.PlaneConicFour
