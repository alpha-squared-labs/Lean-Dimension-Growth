/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneCorrelation
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCentering
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The quarter-scale mean for the complete correlation gives a sharp zero
count at the two chosen prime ideals, with every deleted integral zero restored. -/
public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth.SingleLineRankOneQuadric

theorem primeBox (family : ResidueFamily) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) (arith : OriginalRows family n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → singularCodim G 3 ∧ presentation (geometric G) ∧ family (𝓞 K ⧸ J) n G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,ao,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨d,do',T,diff⟩ := scaledDifference_inShiftPool (1/4) (3/4) (by norm_num) (by norm_num) K n basis A ao
  obtain ⟨a,R,p,b,ap,mean⟩ := centeredAverage family K n hn arith basis u w hw A ao
  obtain ⟨v,vp,recover⟩ := smoothBlock_zeroBox_from_centeredExcept_zeros K n A ao
  obtain ⟨g,gp,deleted⟩ := deletedEndpointBox_bound K n b (by omega) 1 le_rfl
  obtain ⟨T₁,ample⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_gt_atTop
    ((2:ℝ)^finrank ℚ K))
  refine ⟨Real.sqrt (d*a)+v+g,add_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) vp) gp,
    p,max (max 1 T₁) (max T R),?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F hom nz char G geo family
  obtain ⟨⟨one,amp⟩,time,late⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  have bp := zero_lt_one.trans_le one
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
  let U := cutoffProduct (m:=n) basis u t
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  obtain ⟨H,O,adm,corr⟩ := mean B late t ht vol finite outer I J small big apart.symm G char geo family.1 family.2.1 family.2.2
  let S := {y | geomGrid O y}
  have width (x : Vec (𝓞 K) n) (hit : U x≠0) : (fun i ↦ (x i:K))∈integralBox K n (A*B) :=
    ⟨fun i ↦ (outer x hit i).1,fun i ↦ (outer x hit i).2⟩
  obtain ⟨f,val,support,_,identity⟩ := finiteCutoff_openCentered basis u w hw t ht (A*B) finite width J F S
  have supp (x) (hx : x∈f.support) (i) : integralWidth (x i:K) (A*B) := ⟨(support x hx).1 i,(support x hx).2 i⟩
  obtain ⟨D,_,pool,signed⟩ := diff B time I small
  let sumE := ∑ x∈f.support, {y | eval y F∈I}.indicator (fun z ↦ f z) x
  let den := (B^(1/4:ℝ))^n
  let meanF := (∑ h∈D,|finiteShiftPair f f h|)/den
  have avg : meanF≤a*B^((n:ℝ)-13/4) := by
    apply le_trans (le_of_eq ?_) (corr D pool)
    apply congrArg (·/den)
    apply Finset.sum_congr rfl
    intro h _
    rw [←identity h];simp
  have degree := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have sq : |sumE|^2≤d*B^((n:ℝ)-3/4)*meanF := signed F f nz degree supp
  have num : |sumE|≤Real.sqrt (d*a)*B^((n:ℝ)-2) := by
    have upper := sq.trans (mul_le_mul_of_nonneg_left avg (mul_nonneg (zero_le_one.trans do') (Real.rpow_nonneg bp.le _)))
    have square : (Real.sqrt (d*a)*B^((n:ℝ)-2))^2=d*B^((n:ℝ)-3/4)*(a*B^((n:ℝ)-13/4)) := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (zero_le_one.trans do') ap),←Real.rpow_mul_natCast bp.le,
        show ((n:ℝ)-2)*(2:ℕ)=((n:ℝ)-3/4)+((n:ℝ)-13/4) by push_cast;ring,Real.rpow_add bp]
      ring
    exact le_of_sq_le_sq (upper.trans_eq square.symm) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg bp.le _))
  have spacious : (2:ℝ)^finrank ℚ K*(1*B)<J.absNorm := calc
    _ < B^(1/4:ℝ)*B := by rw [one_mul];exact mul_lt_mul_of_pos_right (ample B amp) bp
    _ = B^(5/4:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  let bad := {x : Vec (𝓞 K) n | eval x F=0 ∧ red x∉S}
  have dropped : CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) B) ∧ x∈bad} (g*B^((n:ℝ)-2)) := by
    apply (deleted B one J spacious F H O geo adm).subset
    intro x hx
    refine ⟨⟨fun i ↦ (hx.1 i).1,fun i ↦ ?_⟩,hx.2⟩
    simpa only [one_mul] using (hx.1 i).2
  let W (x) := if red x∈S then U x else 0
  have unit (x) : 0≤W x ∧ W x≤1 := by
    dsimp only [W]
    split
    · exact cutoffProduct_unit basis (fun z ↦ (hw z).2) t x
    · norm_num
  have rep (x) : f x=W x*integralCentered F J x := by
    rw [val]
    by_cases inS : red x∈S <;> simp [W,U,red] at inS ⊢
  have major (x) (box : ∀ i,integralWidth (x i:K) B) (zero : eval x F=0) (good : x∉bad) : W x=1 :=
    (ite_eq_left (show red x∈S from Classical.byContradiction fun no ↦ good ⟨zero,no⟩)).trans (inner x box)
  have count := recover B one (1/4) (by norm_num) I J (by norm_num;exact small) (by norm_num;exact big)
    F nz degree bad _ dropped W f unit rep major supp
  apply count.weaken
  change |sumE|+v*B^((n:ℝ)-2)+g*B^((n:ℝ)-2)≤_
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add num le_rfl) le_rfl

end DimensionGrowth.SingleLineRankOneQuadric
