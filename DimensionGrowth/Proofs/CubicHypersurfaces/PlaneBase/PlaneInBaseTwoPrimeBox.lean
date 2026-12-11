/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBasePrimeCorrelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBasePrimeDiagonal
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRankEightBox
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRankEightBox
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCentering
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The rank-eight open in its original number-field box. The original
one-third scalar table, the masked opposite average and the vertex
diagonal use a common cutoff at both endpoints. -/
public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

theorem planeBase_rankEightPrimeBox_of_nonoppositeRows
    (single : PlaneBaseOriginalSingle) (gauss : Claim.quadraticAndScalarSums) (budget : Claim.arithmeticDisplacementBudget)
    (localRows : ∀ n,8≤n → PlaneBaseNonoppositeRows n) : PlaneBaseRankEightPrimeBox := by
  unfold PlaneBaseRankEightPrimeBox
  intro K _ _ n fit
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,ao,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨p,e,R,ep,off⟩ := planeBase_primeCorrelation gauss budget K n fit (localRows n fit) basis u w hw A ao
  obtain ⟨M₀,m₀,diagAt⟩ := planeBase_primeDiagonal single budget K n fit basis u w hw
  let M := max M₀ A
  have am : A≤M := le_max_right ..
  have mo := ao.trans am
  obtain ⟨c,cp,T₁,diag⟩ := diagAt M (le_max_left ..)
  obtain ⟨a,ao',T₂,difference⟩ := scaledDifference_inShiftPool (1/3) (2/3) (by norm_num) (by norm_num) K n basis A ao
  obtain ⟨v,vp,mean⟩ := smoothBlock_centeringMean K n A ao
  let total := c+e
  have totalPos : 0≤total := add_nonneg cp ep
  refine ⟨max 3 p,Real.sqrt (a*total)+v,max (max 1 R) (max T₁ T₂),
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) vp,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F hom nz char G geo family
  obtain ⟨⟨one,offLate⟩,diagLate,diffLate⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  have bp := zero_lt_one.trans_le one
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
  let S := {x | (hessian G x).rank=8}
  let U := cutoffProduct (m:=n) basis u t
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  have width (x : Vec (𝓞 K) n) (hit : U x≠0) : (fun i ↦ (x i:K))∈integralBox K n (A*B) :=
    ⟨fun i ↦ (outer x hit i).1,fun i ↦ (outer x hit i).2⟩
  obtain ⟨f,val,support,_,identity⟩ := finiteCutoff_openCentered basis u w hw t ht (A*B) finite width J F S
  have supp (x) (hx : x∈f.support) (i) : integralWidth (x i:K) (A*B) := ⟨(support x hx).1 i,(support x hx).2 i⟩
  have suppM (x) (hx : x∈f.support) : x∈physicalShiftBox K n (M*B) :=
    ⟨fun i ↦ (support x hx).1 i,fun i v ↦ ((support x hx).2 i v).trans (mul_le_mul_of_nonneg_right am bp.le)⟩
  obtain ⟨E⟩ := planeBase_originalEndpoint G ((le_max_left ..).trans_lt char) geo family.2
  have original (x) : f x=U x*(centered G S (red x)).re := by
    rw [val x]
    by_cases hit : red x∈S
    · have eq : centered G S (red x)=(centeredReal G (red x):ℂ) := by
        rw [centeredReal_coe];simp [centered,hit]
      rw [ite_eq_left hit,eq,Complex.ofReal_re,centeredReal_integralReduction J F x]
    · rw [ite_eq_right hit];simp [centered,hit]
  obtain ⟨D,_,pool,signed⟩ := difference B diffLate I small
  have widths (h) (hh : h∈D) (i) : h i∈I ∧ integralWidth (h i:K) (M*B) :=
    ⟨(pool hh).1 i,(pool hh).2.1 i,fun v ↦ ((pool hh).2.2 i v).trans (le_mul_of_one_le_left bp.le mo)⟩
  let atVertex (h : Vec (𝓞 K) n) := red h∈vertex G
  let other := D.filter fun h ↦ ¬atVertex h
  let den := (B^(1/3:ℝ))^n
  let powB := B^((n:ℝ)-3-1/3)
  have vertexBound : (∑ h∈D.filter atVertex,|finiteShiftPair f f h|)/den≤c*powB :=
    (diag B diagLate t ht vol I J small big apart G E f original (fun _ hx ↦ suppM _ hx)).2 D widths
  have nonvertex := off B offLate t ht vol finite outer I J small big apart G
    ((le_max_right ..).trans_lt char) geo family.1 family.2 other (fun _ hh ↦ pool (Finset.mem_filter.mp hh).1)
  have otherBound : (∑ h∈other,|finiteShiftPair f f h|)/den≤e*powB := by
    apply le_trans (le_of_eq ?_) nonvertex
    apply congrArg (·/den)
    apply Finset.sum_congr rfl
    intro h _
    rw [←identity h];simp
  have average : (∑ h∈D,|finiteShiftPair f f h|)/den≤total*powB := by
    rw [←Finset.sum_filter_add_sum_filter_not D atVertex (fun h ↦ |finiteShiftPair f f h|),add_div]
    exact (add_le_add vertexBound otherBound).trans_eq (add_mul ..).symm
  let S₀ := {x : Vec (𝓞 K) n | eval x F∈I}
  let signedSum := ∑ x∈f.support,S₀.indicator (fun y ↦ f y) x
  have degree := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have sq := signed F f nz degree supp
  have num : |signedSum|≤Real.sqrt (a*total)*B^((n:ℝ)-2) := by
    have ap := zero_le_one.trans ao'
    have bound := sq.trans (mul_le_mul_of_nonneg_left average (mul_nonneg ap (Real.rpow_nonneg bp.le _)))
    have square : (Real.sqrt (a*total)*B^((n:ℝ)-2))^2=a*B^((n:ℝ)-2/3)*(total*powB) := by
      dsimp only [powB]
      rw [mul_pow,Real.sq_sqrt (mul_nonneg ap totalPos),←Real.rpow_mul_natCast bp.le,
        show ((n:ℝ)-2)*(2:ℕ)=((n:ℝ)-2/3)+((n:ℝ)-3-1/3) by push_cast;ring,Real.rpow_add bp]
      ring
    exact le_of_sq_le_sq (bound.trans_eq square.symm) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg bp.le _))
  obtain ⟨T,memT,mass⟩ := mean B one (1/3) (by norm_num) I J (by norm_num;exact small) (by norm_num;exact big) F nz degree
  let Z := {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n B ∧ eval x F=0 ∧ red x∈S}
  let μ := (J.absNorm:ℝ)⁻¹
  have mp : 0≤μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have wid {x : Vec (𝓞 K) n} (hx : x∈Z) (i) : integralWidth (x i:K) B := ⟨hx.1.1 i,hx.1.2 i⟩
  have wider : B≤(A+2)*B := le_mul_of_one_le_left bp.le (by linarith)
  have sub : Z⊆(T:Set _) := fun x hx ↦ (memT x).mpr ⟨hx.2.1 ▸ I.zero_mem,
    fun i ↦ ⟨(wid hx i).1,fun v ↦ ((wid hx i).2 v).trans wider⟩⟩
  let fin := T.finite_toSet.subset sub
  refine ⟨fin,?_⟩
  change (Z.ncard:ℝ)≤_
  rw [Set.ncard_eq_toFinset_card _ fin,add_mul]
  apply (signedCount T fin.toFinset S₀ f μ (fun x hx ↦ sub (fin.mem_toFinset.mp hx)) (fun x hx ↦ ((memT x).mp hx).1)
    (fun x hx small ↦ (memT x).mpr ⟨small,fun i ↦ ⟨(supp x hx i).1,fun v ↦ ((supp x hx i).2 v).trans
      (mul_le_mul_of_nonneg_right (by linarith) bp.le)⟩⟩) ?_ ?_).trans (add_le_add num mass)
  · intro x hx
    have inZ := fin.mem_toFinset.mp hx
    rw [val,ite_eq_left inZ.2.2,show cutoffProduct basis u t x=1 from inner x (wid inZ),one_mul]
    simp only [integralCentered,inZ.2.1,Submodule.zero_mem,ite_true,μ]
  · intro x _
    rw [val]
    by_cases hit : red x∈S
    · rw [ite_eq_left hit,integralCentered]
      have unit := cutoffProduct_unit (m:=n) basis (fun z ↦ (hw z).2) t x
      by_cases yes : eval x F∈J <;> simp only [yes,ite_true,ite_false,zero_sub]
      · change -μ≤U x*(1-μ)
        nlinarith [mul_le_mul_of_nonneg_right unit.2 mp,unit.1]
      · change -μ≤U x*(-μ)
        nlinarith [mul_le_mul_of_nonneg_right unit.2 mp]
    · rw [ite_eq_right hit];exact neg_nonpos.mpr mp

end DimensionGrowth
