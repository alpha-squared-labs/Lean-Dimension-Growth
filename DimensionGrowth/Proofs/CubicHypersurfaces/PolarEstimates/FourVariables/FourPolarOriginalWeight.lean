/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ArchimedeanResidueTransfer
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ShiftDiagonalBox
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The precise reduction of the polar pencil estimates in singular codimension four correlation
to additive twists of the standard integral-basis product sum. A fixed dilation of the product
cutoff supplies a plateau containing both archimedean endpoints. -/

public noncomputable section
open NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

theorem fourPolar_cutoffPlateau (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (P : ℝ), 1≤P ∧
      (∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) ∧ ∀ (n : ℕ) (t : ℝ), 0<t →
        let W := cutoffProduct (m:=n) b u t
        (Function.support W).Finite ∧
        (∀ x,boxWeight (t^(finrank ℚ K)) x≠0 → W x=1) ∧
        ∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (P*t^(finrank ℚ K)) := by
  obtain ⟨u,w,M,_,mo,hw,cut⟩ := integralBasisCutoff b
  let d := finrank ℚ K
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (2:ℝ) (by norm_num))⁻¹
  let u' (z : ℝ) := u (2⁻¹*z)
  let w' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e w
  refine ⟨u',w',M*2^d,one_le_mul_of_one_le_of_one_le mo (one_le_pow₀ (by norm_num)),?_,?_⟩
  · intro z
    exact hw (2⁻¹*z)
  intro n t tp W
  have scale : W=cutoffProduct b u (2*t) := by
    funext x
    unfold cutoffProduct
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [u']
    congr 1
    ring
  obtain ⟨finite,plateau,outer⟩ := cut n (2*t) (by positivity)
  rw [scale]
  refine ⟨finite,?_,?_⟩
  · intro x hx
    apply plateau
    have box := (shiftBoxWeight_bounds (pow_pos tp (finrank ℚ K)) x).2.2 hx
    intro i
    rw [mul_pow]
    exact ⟨box.1 i,box.2 i⟩
  · intro x hx i
    simpa only [mul_pow,mul_assoc,d] using outer x hx i

omit [NumberField K] in
private theorem shiftProduct_endpoints {d n : ℕ} (b : Basis (Fin d) ℤ (𝓞 K))
    {u : ℝ→ℝ} {w : 𝓢(ℝ,ℂ)} (value : ∀ z,w z=(u z:ℂ)) (t : ℝ) (tp : 0<t)
    (h x : Vec (𝓞 K) n) :
    shiftProduct b w t tp h x=(cutoffProduct b u t (x+h):ℂ)*(cutoffProduct b u t x:ℂ) := by
  simp only [shiftProduct,cutoffProduct,Pi.add_apply,map_add,Int.cast_add,scaledCorrelationWeight_apply,
    smul_eq_mul,value,div_eq_inv_mul,Finset.prod_mul_distrib,Complex.ofReal_prod]

/-- Original real correlation at its actual displacement and prime. The
remaining input is a product-weight sum with the identical centered
residue indicators, uniformly twisted by every linear character. -/
theorem fourPolar_corr_of_productTwists (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (P C B₀ : ℝ), 1≤P ∧ 0<C ∧
      (∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) ∧
      (∀ m t,0<t → ∀ x : Vec (𝓞 K) m,cutoffProduct b u t x≠0 →
        ∀ i,integralWidth (x i:K) (P*t^(finrank ℚ K))) ∧
      ∀ B ≥ B₀, ∀ (t : ℝ) (tp : 0<t), t^(finrank ℚ K)=B →
      ∀ (J : Ideal (𝓞 K)) (big : J∈primeDyad K (B^(6/5:ℝ))),
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
        ∀ (F : Poly (𝓞 K) n) (h : Vec (𝓞 K) n) {X : ℝ}, 0≤X →
          (∀ l, ‖∑' x : Vec (𝓞 K) n,shiftProduct b w t tp h x *
            ((integralCentered F J (x+h):ℂ)*(integralCentered F J x:ℂ))*
            ψ (dot l (Ideal.Quotient.mk J ∘ x))‖≤X) →
          |corr F J B h|≤C*X := by
  obtain ⟨u,w,P,po,hw,cut⟩ := fourPolar_cutoffPlateau b
  obtain ⟨C,cp,B₀,transfer⟩ := archimedeanBoxCorrelation_of_finiteTwists K n po
  refine ⟨u,w,P,C,B₀,po,cp,hw,fun m t tp ↦ (cut m t tp).2.2,?_⟩
  intro B high t tp size J big
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nontriv F h X xp twists
  let W := cutoffProduct (m:=n) b u t
  obtain ⟨finite,plateau,outer⟩ := cut n t tp
  rw [size] at plateau outer
  let T := finite.toFinset
  let Z (x : Vec (𝓞 K) n) := shiftProduct b w t tp h x *
    ((integralCentered F J (x+h):ℂ)*(integralCentered F J x:ℂ))
  let v (x : Vec (𝓞 K) n) := boxWeight B (x+h)*boxWeight B x*integralCentered F J (x+h)*integralCentered F J x
  have supp (x : Vec (𝓞 K) n) : x∈T ↔ W x≠0 := finite.mem_toFinset
  have inside (x : Vec (𝓞 K) n) (hx : boxWeight B x≠0) : x∈T :=
    (supp x).mpr ((plateau x hx).trans_ne one_ne_zero)
  have original : corr F J B h=∑ x∈T,v x := by
    change (∑ᶠ x,v x)=_
    apply finsum_eq_sum_of_support_subset
    intro x hx
    apply inside
    intro zero
    exact hx (by simp [v,zero])
  have total := transfer B high J big ψ nontriv T id Z h xp
    (fun x hx ↦ outer x ((supp x).mp hx)) (by
      intro l
      have finiteSum := twists l
      change ‖∑' x,Z x*ψ (dot l (Ideal.Quotient.mk J ∘ x))‖≤X at finiteSum
      rw [tsum_eq_sum (s:=T) (fun x out ↦ by
        have vanish : cutoffProduct b u t x=0 := not_not.mp (fun hit ↦ out ((supp x).mpr hit))
        simp [Z,shiftProduct_endpoints b (fun z ↦ (hw z).1),vanish])] at finiteSum
      simpa only [id_eq,mul_comm (ψ _) _] using finiteSum)
  have same (x : Vec (𝓞 K) n) :
      (boxWeight B (x+h):ℂ)*(boxWeight B x:ℂ)*Z x=(v x:ℂ) := by
    by_cases a : boxWeight B (x+h)=0
    · simp [a,v]
    by_cases z : boxWeight B x=0
    · simp [z,v]
    simp [Z,v,shiftProduct_endpoints b (fun z ↦ (hw z).1),plateau (x+h) a,plateau x z,mul_assoc]
  simpa only [id_eq,same,←Complex.ofReal_sum,←original,Complex.norm_real,Real.norm_eq_abs] using total

end DimensionGrowth
