/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOriginalMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOppositeAverage
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFivePrimeDiagonal
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! The three proved terms of the marked conic argument on one
actual marked open: omitted original zeros, the diagonal and vertex,
and both endpoints of the opposite-scalar transform. -/
public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth
open EllipticArtinSchreier

/-- A single ground hyperplane works on the original number-field lattice
for all three estimates and every good dyadic pair. The normal frame and
the conic need only be defined over the algebraic closure. In singular
codimension three this includes the rank-one double line. -/
theorem planeConicFive_markedPrimeBudget (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (arithmetic : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 9≤n) (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1)
    (A : ℝ) (one : 1≤A) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) :
    ∃ M₀ : ℝ, 1≤M₀ ∧ ∀ M≥M₀, ∃ C B₀ : ℝ, 0≤C ∧ ∀ B≥B₀,
      ∀ t : ℝ, ∀ ht : 0<t,t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(3/4:ℝ)) →
        ∀ (big : Q∈primeDyad K (B^(5/4:ℝ))), P≠Q →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        let k := 𝓞 K ⧸ Q
        ∀ [Fintype k] (F : Poly (𝓞 K) n), let G := MvPolynomial.map (Ideal.Quotient.mk Q) F
          3<ringChar k → geoForm 3 G → s.marked G →
          ∃ E : PlaneConicFiveEndpointData G s.minimumRank,
            let S := (E.hyperplane : Set (Vec k n))ᶜ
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
  obtain ⟨M₀,large,diag⟩ := planeConicFive_primeDiagonal base ι orth arithmetic 15 K n hn basis u w hw
  obtain ⟨a,B₁,ha,opp⟩ := planeConicFive_maskedOppositeAverage K n (n+15) hn basis u w hw A one s
  obtain ⟨b,hb,lost⟩ := deletedEndpointBox_bound K n (n+15) (by omega) A one
  obtain ⟨B₂,late⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_gt_atTop
    ((2:ℝ)^finrank ℚ K*A)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨M₀,large,?_⟩
  intro M hm
  obtain ⟨c,hc,B₃,moment⟩ := diag M hm
  let C := max a (max b c)
  refine ⟨C,max B₁ (max B₂ B₃),ha.trans (le_max_left ..),?_⟩
  intro B high t ht vol W supp width P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro k _ F G char geo shape
  obtain ⟨E⟩ := planeConicFive_originalMask G char geo (s.data shape).1
  refine ⟨E,?_⟩
  intro S red
  obtain ⟨h₁,htime⟩ := max_le_iff.mp high
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp htime
  obtain ⟨room,bo⟩ := late B h₂
  have bp : 0<B := zero_lt_one.trans_le bo
  have diameter : (2:ℝ)^finrank ℚ K*(A*B)<Q.absNorm := calc
    _ = ((2:ℝ)^finrank ℚ K*A)*B := (mul_assoc ..).symm
    _ < B^(1/4:ℝ)*B := mul_lt_mul_of_pos_right room bp
    _ = B^(5/4:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  let O := (baseSpace E.hyperplane : Set (Vec (Alg k) n))ᶜ
  have grid : {y | geomGrid O y}=S := by
    ext x
    change (extendVec (algebraMap k (Alg k)) x∉baseSpace E.hyperplane) ↔ x∉E.hyperplane
    apply not_congr
    change x∈planeFieldPoints k (baseSpace E.hyperplane) ↔ _
    have eq : planeFieldPoints k (baseSpace E.hyperplane)=E.hyperplane := planeFieldPoints_extension (L:=Alg k) E.hyperplane
    rw [eq]
  have pre : E.quotient ⁻¹' {y | geomGrid E.endpoint.openSet y}=S := Set.ext (planeConicFive_originalMask_points E)
  have up {a' : ℝ} (bound : a'≤C) (p : ℝ) := mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg bp.le p)
  constructor
  · apply ((lost B bo Q diameter F _ O geo E.admissible).weaken
      (up ((le_max_left b c).trans (le_max_right ..)) _)).subset
    rintro x ⟨inside,hx,off⟩
    exact ⟨inside,hx,fun hit ↦ off (grid ▸ (show red x∈{y | geomGrid O y} from hit))⟩
  constructor
  · intro f fv support
    have same := moment B h₃ t ht vol P Q small big apart E.endpoint E.conic E.outputs
      E.normalOpen E.complexity_open E.quotient E.onto
    simp only [←E.equation,pre] at same
    obtain ⟨diagonal,vertexBd⟩ := same E.effective_eq f fv support
    have le : c≤C := (le_max_right b c).trans (le_max_right ..)
    refine ⟨diagonal.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le
      (pow_nonneg bp.le _)) (Nat.cast_nonneg _)),?_⟩
    intro D shifts
    exact (vertexBd D shifts).trans (up le _)
  · intro D pool away
    have result := opp B h₁ t ht vol supp width P Q small big apart.symm G char geo shape
      (baseSpace E.hyperplane) O E.admissible D pool away
    rw [grid] at result
    exact result.trans (up (le_max_left ..) _)

end DimensionGrowth
