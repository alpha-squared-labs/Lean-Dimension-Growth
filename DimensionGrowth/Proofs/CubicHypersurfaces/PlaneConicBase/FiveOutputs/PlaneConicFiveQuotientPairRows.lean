/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOriginalPairRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOriginalMask
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! The five nonopposite rows on the full original grid. Each vertex
coordinate contributes one power of the residue cardinality and cuts
the dual support by one equation. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.PlaneConicFive
open EllipticArtinSchreier

theorem conicRow_quarter : ∀ a∈List.ofFn conicRow,5*a.1-a.2≤23 := by
  rintro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  fin_cases i <;> norm_num [conicRow]

theorem quotientNonoppositeRows (endpoint : Claim.endpointInjection) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (n : ℕ) (hn : 9≤n) :
    let table := quotientFrequencyTable (n-9) (List.ofFn conicRow)
    ∃ (d p : ℕ) (C : ℝ),0<C ∧ (∀ a∈table,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) ∧
      ∀ (k : Type) [Field k] [Fintype k],p<ringChar k → ∀ {F : Poly k n} {r : ℕ}
        (E : PlaneConicFiveEndpointData F r),1≤r → ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F (E.hyperplane : Set (Vec k n))ᶜ
          (fun _ _ a t ↦ a*t*(a+t)≠0) (front z) (back z)) table d C := by
  intro table
  obtain ⟨b,p,C,pos,rows⟩ := markedNonoppositeRows endpoint base ι orth fourier 15
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 9 n b
  refine ⟨d,p,C,pos,quotientFrequency_quarterExponent hn _ (fun a ha ↦ (conicRow_quarter a ha).trans_eq (by norm_num)),?_⟩
  intro k _ _ high F r E hr ψ nt
  have marked := rows k high E.endpoint E.conic E.symmetric (hr.trans E.rank) E.outputs E.normalOpen E.complexity_open ψ nt
  simp only [original_pair_scalarPiece] at marked
  have mask : (E.hyperplane : Set (Vec k n))ᶜ=E.quotient ⁻¹' {x | geomGrid E.endpoint.openSet x} :=
    Set.ext fun x ↦ (planeConicFive_originalMask_points E x).symm
  have use := lift k E.quotient E.onto ψ nt E.endpoint.F {x | geomGrid E.endpoint.openSet x}
    (fun _ _ a t ↦ a*t*(a+t)≠0) C (List.ofFn conicRow) pos.le marked
  rwa [←E.equation,←mask] at use

end DimensionGrowth.PlaneConicFive
