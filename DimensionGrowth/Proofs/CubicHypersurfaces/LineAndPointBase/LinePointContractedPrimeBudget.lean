/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedResidue
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSameOpenPrimeBudget

/-! The three proved terms of the marked conic argument on one
actual marked open: omitted original zeros, the diagonal and vertex,
and both endpoints of the opposite-scalar transform. -/
public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

@[expose] def ContractedResidue.quarter {k : Type} [Field k] {n b : ℕ} {F : Poly k n}
    (D : ContractedResidue F b) : QuarterScaleResidue F b :=
  ⟨D.endpoint,D.quotient,D.onto,D.effective_eq,D.equation,_,D.admissible⟩

theorem contractedQuarterSingle (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (n : ℕ) :
    ∃ (b p : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p<ringChar k → geoForm 3 F → contractedFamily F → ∃ D : ContractedResidue F b,
      ∀ (ψ : AddChar k ℂ) (l : Vec k 8),ψ≠1 →
        ‖singleFT ψ (centered D.endpoint.F {y | geomGrid D.endpoint.openSet y}) l‖≤C*residueSize k^5 := by
  obtain ⟨b,p,C,pos,build⟩ := contractedResidueSingle base ι orth n
  refine ⟨b,p,C,pos,?_⟩
  intro k _ _ F high geo shape
  obtain ⟨D,estimate⟩ := build k F high geo shape
  refine ⟨D,fun ψ l nt ↦ ?_⟩
  change ‖singleFT ψ (centered D.endpoint.F {y | geomGrid D.endpoint.openSet y}) l‖≤_
  apply (estimate ψ l nt).trans
  apply mul_le_mul_of_nonneg_left _ pos.le
  have count : 1≤Fintype.card k := Fintype.card_pos
  exact pow_le_pow_right₀ (show (1:ℝ)≤(Fintype.card k:ℝ) by exact_mod_cast count) (by decide : 4≤5)

/-- On the same descended open used at both endpoints, the omitted
zeros, the diagonal, every reduced-vertex shift and the opposite-scalar
average satisfy the quarter-scale budget in the original box. -/
theorem contractedPrimeBudget (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (arithmetic : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 8≤n) (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1)
    (A : ℝ) (one : 1≤A) :
    ∃ (b p : ℕ) (M₀ : ℝ), 1≤M₀ ∧ ∀ M≥M₀, ∃ C B₀ : ℝ, 0≤C ∧ ∀ B≥B₀,
      ∀ t : ℝ, ∀ ht : 0<t,t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : Q∈primeDyad K (B^(5/4:ℝ))), P≠Q →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        let k := 𝓞 K ⧸ Q
        ∀ [Fintype k] (F : Poly (𝓞 K) n), let G := MvPolynomial.map (Ideal.Quotient.mk Q) F
          p<ringChar k → geoForm 3 G → contractedFamily G →
          ∃ E : ContractedResidue G b,
            let S := E.quotient ⁻¹' {y | geomGrid E.endpoint.openSet y}
            let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk Q ∘ x
            CardBound {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n (A*B) ∧
              eval x F=0 ∧ red x∉S} (C*B^((n:ℝ)-2)) ∧
            (∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered G S (red x)).re) →
              ((f.support : Set _)⊆physicalShiftBox K n (M*B)) →
              (∑ x∈f.support,(f x)^2)≤C*B^n/(Q.absNorm:ℝ) ∧
              ∀ D : Finset (Vec (𝓞 K) n), (∀ h∈D,∀ i,h i∈P ∧ integralWidth (h i:K) (M*B)) →
                (∑ h∈D.filter (fun h ↦ red h∈vertex G),|finiteShiftPair f f h|)/(B^(1/4:ℝ))^n
                  ≤ C*B^((n:ℝ)-3-1/4)) ∧
            ∀ D : Finset (Vec (𝓞 K) n), (D : Set _)⊆shiftPool (K:=K) n P B →
              (∀ h∈D,red h∉vertex G) →
              (∑ h∈D,‖∑' x : Vec (𝓞 K) n,shiftProduct basis w t ht h x*
                (if appendMask S (red h) (red x) then (oppositePhysicalKernel G (red h) (red x):ℂ) else 0)‖)/
                (B^(1/4:ℝ))^n ≤ C*B^((n:ℝ)-13/4) := by
  exact quarterScale_sameOpenPrimeBudget arithmetic K n hn basis u w hw A one (fun _ _ F ↦ contractedFamily F)
    (fun _ _ F b ↦ ContractedResidue F b) (fun D ↦ D.quarter) (contractedQuarterSingle base ι orth n)
    (contractedOriginalLowSupport n) _ (contractedOriginalOppositeRows n hn)

end DimensionGrowth.LinePoint
