/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourBoundaryRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourOriginalRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The six numerical Fourier rows for the actual marked conic endpoint
when its projected output map is generically finite. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

theorem markedGenericOriginalRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (n b : ℕ) :
    ∃ (a p₀ : ℕ) (C : ℝ),0<C ∧ (finiteSupportTable originalRow).length≤a ∧
      ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k n) (D : MarkedResidue F b),
        (endpointNormalForms D.endpoint D.independent).genericallyFinite →
        ∀ (ψ : AddChar k ℂ),ψ≠1 →
          rows (fun y : Vec k (8+8) ↦ D.endpoint.original ψ (front y) (back y) true)
            (finiteSupportTable originalRow) a C := by
  obtain ⟨c,boundary⟩ := projectedBoundaryRanks base ι b
  obtain ⟨a,p,C,pos,count,estimate⟩ := genericOriginalRows base ι orth fourier b c
  refine ⟨a,max 2 p,C,pos,count,?_⟩
  intro k _ _ high F D generic ψ nt
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨e,N,onto,live,out,plane,off⟩ := D.projectedFrame
  let form : ProjectedFrame D.endpoint :=
    ⟨D.independent,generic,e,D.plane,D.conic,N,D.symmetric,(by decide : 1≤2).trans D.rank,
      D.injective,D.restriction,onto,live,out,plane,off⟩
  obtain ⟨S,T,cs,ct,ds,dt,rank⟩ := boundary k odd D.endpoint D.independent e D.plane D.conic N
    onto out plane off D.admissible.1
  exact estimate k (by omega) D.endpoint form D.admissible.1 (admissibleOpen_complement_algebraic D.admissible)
    S T cs ds ct dt ψ nt (rank ψ)

end DimensionGrowth.PlaneConicFour
