/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.ConicOppositeAverage
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
import Mathlib.NumberTheory.LegendreSymbol.Complex
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScalePrimeDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! The quarter-scale estimate in an original box with a fixed descended
endpoint. Each fibre family supplies its own geometric witnesses and the
unrestricted opposite rows. The box estimates use their common quotient. -/
public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth

structure QuarterScaleResidue {k : Type} [Field k] {n : ℕ} (F : Poly k n) (b : ℕ) where
  endpoint : Endpoint k 8 4 4
  quotient : Vec k n →ₗ[k] Vec k 8
  onto : Function.Surjective quotient
  effective_eq : effective F=8
  equation : F=linearPullback quotient endpoint.F
  deleted : Submodule (Alg k) (Vec (Alg k) 8)
  admissible : admissibleOpen deleted endpoint.openSet b

/-- The three box terms are uniform over the residue family, its marked
quotient, and the smooth weights on both original endpoints. -/
theorem quarterScale_sameOpenPrimeBudget
    (arithmetic : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 8≤n) (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1)
    (A : ℝ) (one : 1≤A)
    (family : (k : Type) → [Field k] → Poly k n → Prop)
    (Marked : (k : Type) → [Field k] → Poly k n → ℕ → Type)
    (data : ∀ {k : Type} [Field k] {F : Poly k n} {b : ℕ},Marked k F b → QuarterScaleResidue F b)
    (single : ∃ (b p : ℕ) (T : ℝ),0<T ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p<ringChar k → geoForm 3 F → family k F → ∃ Z : Marked k F b,
      ∀ (ψ : AddChar k ℂ) (l : Vec k 8),ψ≠1 →
        ‖singleFT ψ (centered (data Z).endpoint.F {y | geomGrid (data Z).endpoint.openSet y}) l‖≤T*residueSize k^5)
    (low : ConicOppositeAverage.LowSupport n family)
    (table : List (ℝ × ℕ)) (opposite : ConicOppositeAverage.OriginalRows n family table) :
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
          p<ringChar k → geoForm 3 G → family k G →
          ∃ Z : Marked k G b,
            let E := data Z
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
  obtain ⟨b,p,T,pos,build⟩ := single
  obtain ⟨a,B₁,ha,opp⟩ := ConicOppositeAverage.maskedOppositeAverage K n (n+b) (by omega) basis u w hw A one family low table opposite
  obtain ⟨c₀,c₀p,lost⟩ := deletedEndpointBox_bound K n (n+b) (by omega) A one
  obtain ⟨B₂,late⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_gt_atTop
    ((2:ℝ)^finrank ℚ K*A)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨b,max p 3,max 1 T,le_max_left ..,?_⟩
  intro M hm
  obtain ⟨c,hc,B₃,moment⟩ := quarterScale_primeDiagonal arithmetic vertexDisplacement_budget K n 8
    (by decide) (by decide) hn basis u w hw M ((le_max_left ..).trans hm)
  let C := max a (max c₀ c)
  refine ⟨C,max B₁ (max B₂ B₃),ha.trans (le_max_left ..),?_⟩
  intro B high t ht vol W supp width P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro k _ F G char geo shape
  obtain ⟨Z,ft⟩ := build k G ((le_max_left ..).trans_lt char) geo shape
  refine ⟨Z,?_⟩
  intro E S red
  obtain ⟨h₁,htime⟩ := max_le_iff.mp high
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp htime
  obtain ⟨room,bo⟩ := late B h₂
  have bp : 0<B := zero_lt_one.trans_le bo
  have diameter : (2:ℝ)^finrank ℚ K*(A*B)<Q.absNorm := calc
    _ = ((2:ℝ)^finrank ℚ K*A)*B := (mul_assoc ..).symm
    _ < B^(1/4:ℝ)*B := mul_lt_mul_of_pos_right room bp
    _ = B^(5/4:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  let L := E.quotient
  let D := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let O := D ⁻¹' E.endpoint.openSet
  have adm := admissibleOpen_quotientPreimage L E.admissible (geometricQuotient_surjective L E.onto)
  have grid : {y : Vec k n | geomGrid O y}=S := by
    ext x
    change D (extendVec (algebraMap k (Alg k)) x)∈E.endpoint.openSet ↔
      extendVec (algebraMap k (Alg k)) (L x)∈E.endpoint.openSet
    rw [show D (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
  have up {a' : ℝ} (bound : a'≤C) (p : ℝ) := mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg bp.le p)
  constructor
  · apply ((lost B bo Q diameter F _ O geo adm).weaken
      (up ((le_max_left c₀ c).trans (le_max_right ..)) _)).subset
    rintro x ⟨inside,hx,off⟩
    exact ⟨inside,hx,fun hit ↦ off (grid ▸ (show red x∈{y | geomGrid O y} from hit))⟩
  constructor
  · intro f fv support
    let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
    have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
    let U := {y | geomGrid E.endpoint.openSet y}
    have table (l : Vec k 8) : ‖singleFT ψ (centered E.endpoint.F U) l‖≤M*residueSize k^(8-3) := by
      exact (ft ψ l nt).trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hm) (pow_nonneg (Nat.cast_nonneg _) 5))
    have same := moment B h₃ t ht vol P Q small big apart E.endpoint.F E.quotient E.onto U
    rw [←E.equation] at same
    obtain ⟨diagonal,vertexBd⟩ := same E.effective_eq ψ nt table f fv support
    have le : c≤C := (le_max_right c₀ c).trans (le_max_right ..)
    refine ⟨diagonal.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le
      (pow_nonneg bp.le _)) (Nat.cast_nonneg _)),?_⟩
    intro D shifts
    exact (vertexBd D shifts).trans (up le _)
  · intro D pool away
    have result := opp B h₁ t ht vol supp width P Q small big apart.symm G ((le_max_right ..).trans_lt char) geo shape
      _ O adm D pool away
    rw [grid] at result
    exact result.trans (up (le_max_left ..) _)

end DimensionGrowth
