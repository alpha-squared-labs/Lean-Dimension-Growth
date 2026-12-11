/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveSingleTransform
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScalePrimeDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool

/-! The theta = 1/4 diagonal in the count for four normal variables with positive-dimensional base
for the nine effective variables, with arbitrary vertex in the original number-field lattice. -/
public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth
open EllipticArtinSchreier

/-- At the given prime of good characteristic, all point values and
both shifts use the given marked open. The second-moment and vertex
bounds hold uniformly in the conic, frame, residual and mask. -/
theorem planeConicFive_primeDiagonal (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (arithmetic : Claim.arithmeticDisplacementBudget) (budget : ℕ)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (fit : 9≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) :
    ∃ M₀ : ℝ, 1≤M₀ ∧ ∀ M≥M₀, ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀,
      ∀ t : ℝ, 0<t → t^(finrank ℚ K)=B →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q∈primeDyad K (B^(5/4:ℝ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)], let k := 𝓞 K ⧸ Q
      ∀ (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3),
      (∀ x, (fun i ↦ eval x (E.H i))=planeConicFiveValues A x) →
      E.normalOpen={x | x 0≠0} → complexity E.openSet budget →
      ∀ L : Vec k n →ₗ[k] Vec k 9, Function.Surjective L →
      let G := linearPullback L E.F
      effective G=9 → let O := {y | geomGrid E.openSet y}
      let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk Q) ∘ x
      let W := cutoffProduct (m:=n) basis u t
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered G (L ⁻¹' O) (red x)).re) →
        ((f.support : Set _)⊆physicalShiftBox K n (M*B)) →
        (∑ x∈f.support,(f x)^2)≤C*B^n/(Q.absNorm:ℝ) ∧
        ∀ D : Finset (Vec (𝓞 K) n), (∀ h∈D,∀ i,h i∈P ∧ integralWidth (h i:K) (M*B)) →
          (∑ h∈D.filter (fun h ↦ red h∈vertex G),|finiteShiftPair f f h|)/(B^(1/4:ℝ))^n
            ≤ C*B^((n:ℝ)-3-1/4) := by
  obtain ⟨p,T,pos,single⟩ := planeConicFive_singleTransform base ι orth budget
  refine ⟨max 1 T,le_max_left ..,?_⟩
  intro M large
  obtain ⟨C,cp,B₀,diag⟩ := quarterScale_primeDiagonal
    arithmetic vertexDisplacement_budget K n 9
    (by decide) (by decide) fit basis u w hw M ((le_max_left 1 T).trans large)
  obtain ⟨B₁,limit⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)).eventually_gt_atTop ((p:ℝ)^(finrank ℚ K)))
  refine ⟨C,cp,max B₀ B₁,?_⟩
  intro B high t ht vol P Q small big dis
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ k E A outputs openMask size L onto G eff O red W f val supp
  have good := shiftPrime_largeCharacteristic K (limit B ((le_max_right ..).trans high)) big (Ideal.Quotient.mk Q) Ideal.mk_ker
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  apply diag B ((le_max_left ..).trans high) t ht vol P Q small big dis E.F L onto O eff ψ nt _ f val supp
  intro l
  rw [←singleEndpoint_original_eq_centeredFT E ψ nt]
  apply (single k good E A outputs openMask size ψ l nt).trans
  have q : 1≤residueSize k := by
    unfold residueSize
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  exact mul_le_mul ((le_max_right 1 T).trans large) (pow_le_pow_right₀ q (by decide)) (by positivity)
    (le_trans (by norm_num) ((le_max_left 1 T).trans large))

end DimensionGrowth
