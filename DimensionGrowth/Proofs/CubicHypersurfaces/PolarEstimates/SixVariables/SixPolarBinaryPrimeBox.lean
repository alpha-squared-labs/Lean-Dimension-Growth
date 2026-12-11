/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryAverage
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ResidueEndpointBox
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCentering
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The fifth-scale mean completes the moving-plane two-prime estimate on
the original integral box. The omitted subspace has codimension at least two. -/
public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth.SixPolarBinaryModel

theorem primeBox_of_rows (estimate : BinaryCorrelationEstimate) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        residuePlanePair G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,ao,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨d,do',T,diff⟩ := fifthScaleDifference_inShiftPool K n basis A ao
  obtain ⟨a,R,p,ap,mean⟩ := maskedAverage_of_rows estimate K n hn basis w
  obtain ⟨v,vp,recover⟩ := smoothBlock_zeroBox_from_centeredExcept K n A ao
  obtain ⟨g,gp,deleted⟩ := residueConstructible_box K n (n+(n+1)+1) 1 le_rfl
  obtain ⟨T₁,ample⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop
    ((2:ℝ)^finrank ℚ K))
  refine ⟨Real.sqrt (d*a)+v+g,add_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) vp) gp,
    p,max (max 1 T₁) (max T R),?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F hom nz char G family
  obtain ⟨⟨one,amp⟩,time,late⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  have bp := zero_lt_one.trans_le one
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
  let U := cutoffProduct (m:=n) basis u t
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  obtain ⟨H,rank,corr⟩ := mean B late t ht vol I J small big apart G char family
  let S := (H : Set (Vec (𝓞 K ⧸ J) n))ᶜ
  have width (x : Vec (𝓞 K) n) (hit : U x≠0) : (fun i ↦ (x i:K))∈integralBox K n (A*B) :=
    ⟨fun i ↦ (outer x hit i).1,fun i ↦ (outer x hit i).2⟩
  obtain ⟨f,val,support,_,identity⟩ := finiteCutoff_openCentered basis u w hw t ht (A*B) finite width J F S
  have supp (x) (hx : x∈f.support) (i) : integralWidth (x i:K) (A*B) := ⟨(support x hx).1 i,(support x hx).2 i⟩
  obtain ⟨D,_,pool,signed⟩ := diff B time I small
  let sumE := ∑ x∈f.support, {y | eval y F∈I}.indicator (fun z ↦ f z) x
  let den := (B^(1/5:ℝ))^n
  let meanF := (∑ h∈D,|finiteShiftPair f f h|)/den
  have avg : meanF≤a*B^((n:ℝ)-16/5) := by
    apply le_trans (le_of_eq ?_) (corr D pool)
    apply congrArg (·/den)
    apply Finset.sum_congr rfl
    intro h _
    rw [←identity h];simp
  have degree := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have sq : |sumE|^2≤d*B^((n:ℝ)-4/5)*meanF := signed F f nz degree supp
  have num : |sumE|≤Real.sqrt (d*a)*B^((n:ℝ)-2) := by
    simpa only [add_zero] using fifthScaleDifference_count (η:=0) bp (zero_le_one.trans do') ap sq
      (by simpa only [mul_zero,add_zero] using avg)
  have spacious : (2:ℝ)^finrank ℚ K*(1*B)<J.absNorm := calc
    _ < B^(1/5:ℝ)*B := by rw [one_mul];exact mul_lt_mul_of_pos_right (ample B amp) bp
    _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  let bad := {x : Vec (𝓞 K) n | red x∈H}
  have dim : dimAtMost (baseSpace H : Set (Vec (Alg (𝓞 K ⧸ J)) n)) (n-2 : ℕ) := by
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim,baseSpace_finrank]
    exact_mod_cast (show finrank (𝓞 K ⧸ J) H≤n-2 by omega)
  have dropped : CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) B) ∧ x∈bad} (g*B^((n:ℝ)-2)) := by
    rw [show B^((n:ℝ)-2)=B^(n-2:ℕ) by rw [←Real.rpow_natCast,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]]
    apply (deleted B one J spacious (baseSpace H : Set (Vec (Alg (𝓞 K ⧸ J)) n)) (n-2) (Nat.sub_le ..)
      (quadricZeroCentre_linearSpace_complexity _) dim).subset
    intro x hx
    refine ⟨by simpa only [one_mul] using hx.1,?_⟩
    change red x∈rationalPart (baseSpace H)
    rw [rationalPart_baseSpace]
    exact hx.2
  let W (x) := if red x∈S then U x else 0
  have unit (x) : 0≤W x ∧ W x≤1 := by
    dsimp only [W]
    split
    · exact cutoffProduct_unit basis (fun z ↦ (hw z).2) t x
    · norm_num
  have rep (x) : f x=W x*integralCentered F J x := by
    rw [val]
    by_cases inS : red x∈S <;> simp [W,U,red] at inS ⊢
  have major (x) (box : ∀ i,integralWidth (x i:K) B) (good : x∉bad) : W x=1 :=
    (ite_eq_left (show red x∈S from good)).trans (inner x box)
  have count := recover B one (1/5) (by norm_num) I J (by norm_num;exact small) (by norm_num;exact big)
    F nz degree bad _ dropped W f unit rep major supp
  apply count.weaken
  change |sumE|+v*B^((n:ℝ)-2)+g*B^((n:ℝ)-2)≤_
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add num le_rfl) le_rfl

theorem primeBox (top : Claim.topDegreeTwists) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        residuePlanePair G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) :=
  primeBox_of_rows (binaryCorrelationEstimate_of_topDegreeTwists top) K n hn

end DimensionGrowth.SixPolarBinaryModel
