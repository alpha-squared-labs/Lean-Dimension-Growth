/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourTraceRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourOriginalMask
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! The four nonopposite rows on an eight-coordinate geometric presentation
lift to the original residue field and all original vertex frequencies on
the same descended hyperplane as the physical endpoint estimate. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.ExceptionalFour

/-- The finite-field input is requested only at the complexity of the
single endpoint hyperplane. There is no exclusion on the displacement. -/
@[expose] def GroundEndpointRows : Prop :=
  ∃ (C : ℝ) (d p : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (E : Endpoint k 8 4 4), E.H=forms (Alg k) → E.normalOpen={u | u 1≠0} →
      complexity E.openSet 14 → ∀ (ψ : AddChar k ℂ), ψ≠1 →
        rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) traceTable d C

theorem traceTable_quarter : ∀ a∈traceTable,5*a.1-a.2≤19 := by
  rw [traceTable_values]
  intro a mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> norm_num

theorem originalNonoppositeRows (arith : GroundEndpointRows) (n : ℕ) :
    ∃ (C : ℝ) (d p : ℕ), 0<C ∧ 3≤p ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ (F : Poly k n), geoForm 3 F → exceptionalFour (geometric F) →
        ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
          admissibleOpen H O (n+14) ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 →
            rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | geomGrid O x}
              (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z))
              (quotientFrequencyTable (n-8) traceTable) d C := by
  obtain ⟨C,b,p,cp,rows⟩ := arith
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 8 n b
  refine ⟨C,d,max 3 p,cp,le_max_left ..,?_⟩
  intro k _ _ high F geo model
  obtain ⟨L,E,H,onto,eq,formsE,openE,_,_,adm⟩ := residueOriginalMask F ((le_max_left ..).trans_lt high) geo model
  let ι := algebraMap k (Alg k)
  let P := (L.toMatrix'.map ι).mulVecLin
  let O := P ⁻¹' E.openSet
  refine ⟨baseSpace H,O,adm,?_⟩
  intro ψ nt
  let N := (LinearMap.snd (Alg k) (Vec (Alg k) 4) (Vec (Alg k) 4)).comp E.frame.toLinearMap
  let chart : Chart (Alg k) 4 := ⟨[],[X 1]⟩
  have eqn : E.normalOpen=chart.carrier := by rw [openE];ext z;simp [chart,Chart.carrier]
  have cx : complexity E.normalOpen 6 := eqn ▸ Chart.complexity_carrier (b:=1) (by simp [chart,Chart.bounded])
  have allcx : complexity E.openSet 14 := (show E.openSet=N ⁻¹' E.normalOpen from Set.ext E.open_eq) ▸
    complexity_linearPullback N cx
  have base := rows k ((le_max_right ..).trans_lt high) E formsE openE allcx ψ nt
  simp only [original_pair_scalarPiece] at base
  have sample (x : Vec k n) : P (extendVec ι x)=extendVec ι (L x) := funext fun i ↦
    (ι.map_mulVec L.toMatrix' x i).symm.trans (congrArg ι (congrFun (L.toMatrix'_mulVec x) i))
  have relation : {x | geomGrid O x}=L ⁻¹' {x | geomGrid E.openSet x} := by
    ext x
    change P (extendVec ι x)∈E.openSet ↔ extendVec ι (L x)∈E.openSet
    rw [sample]
  rw [eq,relation]
  exact lift k L onto ψ nt E.F _ (fun _ _ a r ↦ a*r*(a+r)≠0) C traceTable cp.le base

end DimensionGrowth.ExceptionalFour
