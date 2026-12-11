/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.ConicOppositeAverage
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveMarkedOpposite
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionAverage
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletedGrid
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
import Mathlib.NumberTheory.LegendreSymbol.Complex
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The five-output conic, at the two original number-field primes.
Outside the vertex the masked opposite term uses the same open at
both endpoints and both deleted-hyperplane errors are included. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- The actual small-prime shifts of geometric Hessian rank at most two
save four factors of the short scale, uniformly in the reduced cubic. -/
theorem planeConicFive_lowShiftCount (K : Type) [Field K] [NumberField K] (n : ℕ) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) :
    ∃ a ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/4:ℝ)
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(5/4:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → s.marked F →
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
            let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
            let low := fun h ↦ (hessian (geometric F) (extendVec (algebraMap k (Alg k)) (red h))).rank ≤ 2
            (D.card:ℝ) ≤ a*L^n ∧ ((D.filter low).card:ℝ) ≤ a*L^(n-4) :=
  ConicOppositeAverage.lowShiftCount K n (fun _ _ F ↦ s.marked F) (planeConicFive_originalLowSupport n s)

/-- Averaging the two deleted endpoints over the actual shifts at the selected
ideals. Both the members and their hyperplane masks may vary with the prime. -/
theorem planeConicFive_deletedOppositeAverage (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 4≤n)
    (A : ℝ) (one : 1≤A) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)), I ∈ primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : J ∈ primeDyad K (B^(5/4:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n), 3<ringChar k → geoForm 3 F → s.marked F →
        ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
        ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _) ⊆ shiftPool (K:=K) n I B →
        ∀ (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
          (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
            ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
          let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
          let S := {x | geomGrid O x}
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/(B^(1/4:ℝ))^n ≤
              C*B^((n:ℝ)-13/4) :=
  ConicOppositeAverage.deletedOppositeAverage K n b hn A one (fun _ _ F ↦ s.marked F) (planeConicFive_originalLowSupport n s)

/-- Any compact smooth box cutoff as in the two-prime difference supplies
the correlation weight at both endpoints. The same open is used at both endpoints for every displacement, outside the vertex. -/
theorem planeConicFive_maskedOppositeAverage (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 9≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) :
    ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ t : ℝ, ∀ ht : 0<t, t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n),
          3<ringChar k → geoForm 3 F → s.marked F →
          ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
            let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
            let S := {x | geomGrid O x}
            ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
              (∀ h∈D,red h∉vertex F) →
              (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*
                (if appendMask S (red h) (red x)
                 then (oppositePhysicalKernel F (red h) (red x):ℂ) else 0)‖)/(B^(1/4:ℝ))^n
                ≤ C*B^((n:ℝ)-13/4) :=
  ConicOppositeAverage.maskedOppositeAverage K n b (by omega) basis u w hw A one (fun _ _ F ↦ s.marked F) (planeConicFive_originalLowSupport n s)
    _ (planeConicFive_markedOppositeRows n hn s)

end DimensionGrowth
