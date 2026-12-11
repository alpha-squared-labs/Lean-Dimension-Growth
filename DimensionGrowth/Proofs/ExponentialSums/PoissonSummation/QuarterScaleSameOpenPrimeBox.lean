/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSameOpenCorrelation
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
namespace DimensionGrowth

theorem quarterScale_sameOpenPrimeBox (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n)
    (family : (k : Type) → [Field k] → Poly k n → Prop)
    (Marked : (k : Type) → [Field k] → Poly k n → ℕ → Type)
    (data : ∀ {k : Type} [Field k] {F : Poly k n} {b : ℕ},Marked k F b → QuarterScaleResidue F b)
    (single : ∃ (b p : ℕ) (T : ℝ),0<T ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p<ringChar k → geoForm 3 F → family k F → ∃ Z : Marked k F b,
      ∀ (ψ : AddChar k ℂ) (l : Vec k 8),ψ≠1 →
        ‖singleFT ψ (centered (data Z).endpoint.F {y | geomGrid (data Z).endpoint.openSet y}) l‖≤T*residueSize k^5)
    (low : ConicOppositeAverage.LowSupport n family)
    (table : List (ℝ × ℕ)) (opposite : ConicOppositeAverage.OriginalRows n family table)
    (localRows : ∀ b,QuarterScaleMarkedRows n family Marked data b) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → family _ G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,ao,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨d,do',T,diff⟩ := scaledDifference_inShiftPool (1/4) (3/4) (by norm_num) (by norm_num) K n basis A ao
  obtain ⟨b,p₁,M₀,_,atM⟩ := quarterScale_sameOpenPrimeBudget budget K n hn basis u w hw A ao
    family Marked data single low table opposite
  obtain ⟨e,R,p,ep,mean⟩ := quarterScale_sameOpenCorrelation budget K n hn b family Marked data (localRows b) basis u w hw A
  let M := max M₀ A
  have am : A≤M := le_max_right ..
  have mo := ao.trans am
  obtain ⟨c,B₁,cp,dataBox⟩ := atM M (le_max_left ..)
  obtain ⟨v,vp,recover⟩ := smoothBlock_zeroBox_from_centeredExcept_zeros K n A ao
  let a := c+(e+c)
  have ap : 0≤a := add_nonneg cp (add_nonneg ep cp)
  refine ⟨Real.sqrt (d*a)+v+c,add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) vp) cp,
    max p₁ p,max (max 1 B₁) (max T R),?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F hom nz char G geo shape
  obtain ⟨⟨one,early⟩,time,late⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  have bp := zero_lt_one.trans_le one
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
  let U := cutoffProduct (m:=n) basis u t
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  obtain ⟨Z,lost,diagonal,oppBound⟩ := dataBox B early t ht vol finite outer I J small big apart F
    ((le_max_left ..).trans_lt char) geo shape
  let E := data Z
  let S := E.quotient ⁻¹' {y | geomGrid E.endpoint.openSet y}
  have width (x : Vec (𝓞 K) n) (hit : U x≠0) : (fun i ↦ (x i:K))∈integralBox K n (A*B) :=
    ⟨fun i ↦ (outer x hit i).1,fun i ↦ (outer x hit i).2⟩
  obtain ⟨f,val,support,_,identity⟩ := finiteCutoff_openCentered basis u w hw t ht (A*B) finite width J F S
  have supp (x) (hx : x∈f.support) (i) : integralWidth (x i:K) (A*B) := ⟨(support x hx).1 i,(support x hx).2 i⟩
  obtain ⟨D,_,pool,signed⟩ := diff B time I small
  let sumE := ∑ x∈f.support, {y | eval y F∈I}.indicator (fun z ↦ f z) x
  let den := (B^(1/4:ℝ))^n
  let meanF := (∑ h∈D,|finiteShiftPair f f h|)/den
  let atVertex (h : Vec (𝓞 K) n) := red h∈vertex G
  let other := D.filter fun h ↦ ¬atVertex h
  have widths (h) (hh : h∈D) (i) : h i∈I ∧ integralWidth (h i:K) (M*B) :=
    ⟨(pool hh).1 i,(pool hh).2.1 i,fun v ↦ ((pool hh).2.2 i v).trans (le_mul_of_one_le_left bp.le mo)⟩
  have suppM (x) (hx : x∈f.support) : x∈physicalShiftBox K n (M*B) :=
    ⟨fun i ↦ (support x hx).1 i,fun i v ↦ ((support x hx).2 i v).trans (mul_le_mul_of_nonneg_right am bp.le)⟩
  have original (x) : f x=U x*(centered G S (red x)).re := by
    rw [val x]
    by_cases hit : red x∈S
    · have eq : centered G S (red x)=(centeredReal G (red x):ℂ) := by
        rw [centeredReal_coe];simp [centered,hit]
      rw [ite_eq_left hit,eq,Complex.ofReal_re,centeredReal_integralReduction J F x]
    · rw [ite_eq_right hit];simp [centered,hit]
  have vtx := (diagonal f original suppM).2 D widths
  have subset : (other : Set _)⊆shiftPool (K:=K) n I B := fun h hh ↦ pool (Finset.mem_filter.mp hh).1
  have away (h) (hh : h∈other) : red h∉vertex G := (Finset.mem_filter.mp hh).2
  have opp := oppBound other subset away
  have corr := mean B late t ht vol finite outer I J small big apart Z
    ((le_max_right ..).trans_lt char) shape other subset
  have off : (∑ h∈other,|finiteShiftPair f f h|)/den≤(e+c)*B^((n:ℝ)-13/4) := by
    apply le_trans (le_of_eq ?_) (corr.trans ((add_le_add le_rfl opp).trans_eq (add_mul ..).symm))
    apply congrArg (·/den)
    apply Finset.sum_congr rfl
    intro h _
    rw [←identity h];simp
  have avg : meanF≤a*B^((n:ℝ)-13/4) := by
    dsimp only [meanF]
    rw [←Finset.sum_filter_add_sum_filter_not D atVertex (fun h ↦ |finiteShiftPair f f h|),add_div]
    rw [show (n:ℝ)-3-1/4=(n:ℝ)-13/4 by ring] at vtx
    exact (add_le_add vtx off).trans_eq (add_mul ..).symm
  have degree := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have sq : |sumE|^2≤d*B^((n:ℝ)-3/4)*meanF := signed F f nz degree supp
  have num : |sumE|≤Real.sqrt (d*a)*B^((n:ℝ)-2) := by
    have upper := sq.trans (mul_le_mul_of_nonneg_left avg (mul_nonneg (zero_le_one.trans do') (Real.rpow_nonneg bp.le _)))
    have square : (Real.sqrt (d*a)*B^((n:ℝ)-2))^2=d*B^((n:ℝ)-3/4)*(a*B^((n:ℝ)-13/4)) := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (zero_le_one.trans do') ap),←Real.rpow_mul_natCast bp.le,
        show ((n:ℝ)-2)*(2:ℕ)=((n:ℝ)-3/4)+((n:ℝ)-13/4) by push_cast;ring,Real.rpow_add bp]
      ring
    exact le_of_sq_le_sq (upper.trans_eq square.symm) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg bp.le _))
  let bad := {x : Vec (𝓞 K) n | eval x F=0 ∧ red x∉S}
  have dropped : CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) B) ∧ x∈bad} (c*B^((n:ℝ)-2)) := by
    apply lost.subset
    intro x hx
    exact ⟨⟨fun i ↦ (hx.1 i).1,fun i v ↦ ((hx.1 i).2 v).trans (le_mul_of_one_le_left bp.le ao)⟩,hx.2⟩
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
  change |sumE|+v*B^((n:ℝ)-2)+c*B^((n:ℝ)-2)≤_
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add num le_rfl) le_rfl

end DimensionGrowth
