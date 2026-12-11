/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldQuotientBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryCritical
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Reduction of the count for cones over cubic fivefolds to rank two at the height of the new quotient.
All occurrences of a minimum or an image width retain their quotient map. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Short directions can leave any prescribed m ≥ 7 coordinates. The
rank-seven hypothesis survives every linear coordinate change on that quotient. -/
theorem shortRankSeven_count (quotient : Claim.shortVertexQuotient)
    (K : Type) [Field K] [NumberField K] (r m : ℕ) (hm : 7 ≤ m) (D : ℝ) (hD : 0 < D)
    (base : withEpsilon K m (fun F _ ↦ effective F = 7)) :
    withEpsilon K (r+m) (fun F B ↦ effective F = 7 ∧
      ∃ (G : Poly K 7) (L : Vec K (r+m) →ₗ[K] Vec K 7), Function.Surjective L ∧
        (∀ x, eval x F = eval (L x) G) ∧ relMinimum (LinearMap.ker L) r ≤ D*B) := by
  have coord : withEpsilon K m (fun G _ ↦ ∃ G' : Poly K m, effective G' = 7 ∧
      ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ x, eval x G = eval (e x) G') := by
    apply base.monoFamily
    rintro F _ _ ⟨G,rank,e,values⟩
    exact (surjectiveQuotient_effective e.toLinearMap e.surjective values).trans rank
  intro η hη
  obtain ⟨C,hC,count⟩ := quotient K r m (by omega) (fun G ↦ effective G = 7) (2*D)
    (by positivity) coord η hη
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,G,L,onto,values,short⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have enough : r ≤ finrank K (LinearMap.ker L) := by omega
  obtain ⟨P,Q,sur,factors,minBound⟩ := shortQuotient_of_minimum (r := r) (m := m) L G enough
    (mul_nonneg hD.le (by linarith)) short
  have newValues (x) := (values x).trans (factors x)
  exact count F geo B hB ⟨P,Q,(surjectiveQuotient_effective Q sur newValues).symm.trans rank,
    sur,newValues,by rwa [mul_assoc]⟩

/-- In at least ten variables, three long directions pay for the linear
count. A short third-from-last direction leaves a nine-coordinate quotient. -/
theorem fivefoldBase_largeRankLow (quotient : Claim.shortVertexQuotient) (frames : Claim.quotientMonomials)
    (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima) (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (a : ℕ)
    (nine : withEpsilon K 9 (fun G _ ↦ effective G = 7)) :
    withEpsilon K ((a+1)+9) (fun F B ↦ effective F = 7 ∧ coeffHeight F ≤ B^(5/6:ℝ)) := by
  obtain ⟨A,hA,frame⟩ := frames K ((a+1)+9) 7
  obtain ⟨c,hc,minima⟩ := lattice K ((a+1)+9)
  have ap := zero_lt_one.trans hA
  let D := c*A*A^(7/2:ℝ)
  have one : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hA.le)
    (Real.one_le_rpow hA.le (by norm_num))
  have small := shortRankSeven_count quotient K (a+1) 9 (by decide) D (zero_lt_one.trans_le one) nine
  have linear := linearQuotientBox_count boxes lattice lin K ((a+1)+9) a 3 6 (by decide)
    (by omega) (A*A) (A^6*A^(7/2:ℝ)) (by positivity)
  intro η hη
  obtain ⟨C,hC,count⟩ := (small.union linear) η hη
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,low⟩
  have bo : 1 ≤ B := by linarith
  obtain ⟨G,w,L,onto,values,weights,vertex,box⟩ := frame F geo rank
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rank
  have geoG := surjectiveQuotient_geoForm L onto geo values
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kerRank : finrank K (LinearMap.ker L) = a+3 := by omega
  apply count F geo B hB
  by_cases short : relMinimum (LinearMap.ker L) (a+1) ≤ D*B
  · exact Or.inl ⟨rank,G,L,onto,values,short⟩
  have long : B ≤ relMinimum (LinearMap.ker L) (a+1) :=
    (le_mul_of_one_le_left (zero_le_one.trans bo) one).trans (le_of_lt (lt_of_not_ge short))
  rcases sevenVariableCubic_weightSplit geoG.1 rankG weights with light | ⟨p,degree,budget⟩
  · exact (short (vertexMinimum_of_weightSum _ kerRank (by decide) hc hA.le (Height.one_le_mulHeight _)
      bo (by norm_num) low light (by norm_num) (minima _).2.1 vertex)).elim
  · exact Or.inr ⟨G,L,p,_,onto,values,degree,kerRank,long,box B bo,
      weightedLinearQuotientWidths p w hA.le (Height.one_le_mulHeight _) bo (by norm_num)
        (by norm_num) weights.1 low budget (by norm_num : (5/6:ℝ)*(7/2) ≤ (3:ℕ))⟩

/-- A single seven-coordinate frame witnessing the remaining case.
The normality test, height and two long directions are recomputed in nine
coordinates before this family is used. -/
def fivefoldHeavyFrame {K : Type} [Field K] [NumberField K] (A : ℝ) (F : Poly K 9) (B : ℝ)
    (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7) : Prop :=
    Function.Surjective L ∧
    (∀ x, eval x F = eval (L x) G) ∧ normalWeights G w ∧
    planeHeight (LinearMap.ker L) ≤ A*(A*coeffHeight F)^(∑ i, w i) ∧
    (∀ R ≥ (1:ℝ), L '' integralBox K 9 R ⊆ rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) ∧
    B < relMinimum (LinearMap.ker L) 1 ∧
    13/5 < (∑ i, w i)-2*w (Tuple.sort w 0) ∧
    (∀ p : Fin 7, G.degreeOf p = 1 → 13/5 < ∑ i ∈ Finset.univ.erase p, w i) ∧
    sevenVariableHeavyCases G w

def fivefoldRankTwoResidual {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 9 := fun F B ↦
  effective F = 7 ∧ ¬singularCodim F 1 ∧ coeffHeight F < B^(19/25:ℝ) ∧
    ∃ G w L, fivefoldHeavyFrame A F B G w L

def fivefoldHeavyFibrePoints {K : Type} [Field K] [NumberField K] (F : Poly K 9) (G : Poly K 7)
    (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7) (R : ℝ) : Set (Vec K 9) :=
  let S := L '' zeroBox F R
  let σ := Tuple.sort w
  {x ∈ heavyUndistinguished F L w R |
    eval (L x) (pderiv (σ 6) G) ≠ 0 ∧
    ((w (σ 3) ≤ 1/2 ∧ sortedFibreIsKernel (m := 4) (h := 3) G S (L x) σ) ∨
     (1/2 < w (σ 3) ∧ sortedFibreIsKernel (m := 3) (h := 4) G S (L x) σ ∧
       fourHeavyRegularDifference G S (L x) σ))}

/-- On the remaining fibres the derivative in the heaviest coordinate is
nonzero and the actual differences span its full evaluation hyperplane. -/
def fivefoldHeavyFibreEstimate (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∀ M ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ) (G : Poly K 7)
    (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7), geoForm 3 F → 2 ≤ B → effective F = 7 →
    ¬singularCodim F 1 → coeffHeight F < B^(19/25:ℝ) → fivefoldHeavyFrame A F B G w L →
    CardBound (fivefoldHeavyFibrePoints F G w L (M*B)) (C*B^(7+η))

/-- The rank-two count in the branch with three heavy coordinates. Their partials
span the binary quadrics, and the differences in the actual enlarged box span
the evaluation kernel. -/
def fivefoldThreeHeavyEstimate (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∀ M ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ) (G : Poly K 7)
    (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7), geoForm 3 F → 2 ≤ B → effective F = 7 →
    ¬singularCodim F 1 → coeffHeight F < B^(19/25:ℝ) → fivefoldHeavyFrame A F B G w L →
    w (Tuple.sort w 3) ≤ 1/2 → CardBound (fivefoldHeavyFibrePoints F G w L (M*B)) (C*B^(7+η))

theorem fivefoldHeavyFibreEstimate_of_three (rect : Claim.rectangularCone) (K : Type) [Field K] [NumberField K]
    (A : ℝ) (hA : 1 ≤ A) (three : fivefoldThreeHeavyEstimate K A) : fivefoldHeavyFibreEstimate K A := by
  obtain ⟨H,hH,height⟩ := fourHeavyBaseMap_height K A hA
  intro M hM η hη
  obtain ⟨a,ha,small⟩ := three M hM η hη
  obtain ⟨b,hb,large⟩ := fourHeavy_regularFibreCount rect K H η hH hη
  have mp := zero_lt_one.trans_le hM
  refine ⟨a+b*M^(7+η),by positivity,?_⟩
  intro F B G w L geo hB rank normal low frame
  let σ := Tuple.sort w
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have extra : 0 < b*M^(7+η) := by positivity
  by_cases mid : w (σ 3) ≤ 1/2
  · exact (small F B G w L geo hB rank normal low frame mid).weaken (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right extra.le) (by positivity))
  have heavy := lt_of_not_ge mid
  obtain ⟨sur,values,weights,_,box,_,_,_,_⟩ := frame
  have hom := (surjectiveQuotient_geoForm L sur geo values).1
  have rg := (surjectiveQuotient_effective L sur values).symm.trans rank
  have cost := (sevenVariable_fourHeavyWeights hom rg weights heavy).2.2
  have sum : (∑ i : Fin 3, w (σ (i.castAdd 4))) ≤ 1 := by
    rw [Fin.sum_univ_three]
    change w (σ 0)+w (σ 1)+w (σ 2) < 3/4 at cost
    change w (σ 0)+w (σ 1)+w (σ 2) ≤ 1
    linarith
  have expand := le_mul_of_one_le_left bp.le hM
  have low' := low.le.trans (((Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one B)).trans expand)
  have hJ := height L σ w (coeffHeight F) (M*B) sur (Height.one_le_mulHeight _) low' sum
    (by simpa only [mul_one] using box 1 le_rfl)
  have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have big := large G w L σ (zeroBox F (M*B)) (M*B) hom weights sur (fun i ↦
    heavy.trans_le (sorted (show (3:Fin 7) ≤ Fin.natAdd 3 i by change 3 ≤ 3+i.val; omega)))
    (hB.trans expand) (fun _ hx ↦ hx.1) hJ
  apply (big.subset (S := fivefoldHeavyFibrePoints F G w L (M*B)) ?_).weaken
  · rw [Real.mul_rpow mp.le bp.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity)
  · intro p hp
    obtain ⟨point,_,cases⟩ := hp
    exact ⟨point.1,((cases.resolve_left (fun h ↦ mid h.1)).2)⟩

theorem fivefoldRankTwo_of_heavyFibres (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (A : ℝ) (hA : 1 < A) (hard : fivefoldHeavyFibreEstimate K A) : withEpsilon K 9 (fivefoldRankTwoResidual A) := by
  let idCoord := LinearEquiv.refl K (Vec K 9)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨D,hD,cheap⟩ := fivefoldHeavy_distinguishedCount lattice K A M hA.le hM
  obtain ⟨J,hJ,cut⟩ := quotientIntersectionBox_degree boxes K 9 8 (by decide)
  intro η hη
  obtain ⟨C,hC,expensive⟩ := hard M hM η hη
  refine ⟨J*M^7+D+C,by positivity,?_⟩
  rintro F geo B hB ⟨rank,normal,low,G,w,L,data⟩
  have ⟨sur,values,weights,_,box,long,_,_,cases⟩ := data
  have bo : 1 ≤ B := by linarith
  have first := cheap F L w B sur (fun i ↦ (weights.1 i).1) bo low.le (box _ (one_le_mul_of_one_le_of_one_le hM bo)) long.le
  have second := expensive F B G w L geo hB rank normal low data
  have geoG := surjectiveQuotient_geoForm L sur geo values
  have rankG := (surjectiveQuotient_effective L sur values).symm.trans rank
  let σ := Tuple.sort w
  obtain ⟨E,edeg,proper,test⟩ := fivefoldHeavy_fibreTest geoG rankG weights
  have exceptional := cut 7 L F G E sur values geo edeg proper
    (M*B) (one_le_mul_of_one_le_of_one_le hM bo)
  norm_num only [show (9:ℝ)-2 = 7 by norm_num,Real.rpow_ofNat,mul_pow] at exceptional
  have zeros : ∀ z ∈ L '' zeroBox F (M*B), eval z G = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (values x).symm.trans hx.2
  have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have total := ((exceptional.union first).union second).subset (S := zeroBox F (M*B)) (by
    intro x hx
    by_cases regular : eval (L x) E = 0
    · exact Or.inl (Or.inl ⟨hx,regular⟩)
    by_cases witness : distinguishedByFive (L '' zeroBox F (M*B)) w (L x)
    · exact Or.inl (Or.inr ⟨hx,witness⟩)
    obtain ⟨nonzero,smooth⟩ := test (L x) regular
    refine Or.inr ⟨⟨hx,witness⟩,nonzero,?_⟩
    rcases cases with ⟨three,mid,_⟩ | ⟨four,_,sides,_⟩
    · have dim := threeHeavy_fibreDirections geoG.1 rankG weights three mid witness
      refine Or.inl ⟨mid,sortedFibreIsKernel_of_rank (m := 4) (h := 3) (y := L x) geoG.1 weights zeros ⟨x,hx,rfl⟩ σ
        (fun i ↦ three.trans_le (sorted (show (4:Fin 7) ≤ Fin.natAdd 4 i by change 4 ≤ 4+i.val; omega)))
        (Nat.succ_le_succ dim) ⟨2,nonzero⟩⟩
    · have small : w (Tuple.sort w 2) ≤ 1/2 := by
        change w (Tuple.sort w 0)+w (Tuple.sort w 2) < 1/2 at sides
        linarith [(weights.1 (Tuple.sort w 0)).1]
      have dim := fourHeavy_fibreDirections geoG.1 rankG weights small witness
      have full := sortedFibreIsKernel_of_rank (m := 3) (h := 4) (y := L x) geoG.1 weights zeros ⟨x,hx,rfl⟩ σ
        (fun i ↦ four.trans_le (sorted (show (3:Fin 7) ≤ Fin.natAdd 3 i by change 3 ≤ 3+i.val; omega)))
        (Nat.succ_le_succ dim) ⟨3,nonzero⟩
      exact Or.inr ⟨four,full,smooth four _ full⟩)
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (total.2.trans ?_)⟩
  norm_num only [Nat.cast_ofNat,show (9:ℝ)-2 = 7 by norm_num]
  have grow : B^7 ≤ B^(7+η) := (Real.rpow_ofNat B 7).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le bo (by linarith))
  calc
    _ = (J*M^7+D)*B^7 + C*B^(7+η) := by ring
    _ ≤ (J*M^7+D)*B^(7+η) + C*B^(7+η) := by gcongr
    _ = _ := by ring

theorem fivefoldRankTwo_of_residual (strong : Claim.strongCoefficientCutoff)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (quotient : Claim.shortVertexQuotient)
    (frames : Claim.quotientMonomials) (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (rect : Claim.rectangularCone) (five : Claim.cubicFivefolds)
    (six : Claim.cubicSixfolds) (K : Type) [Field K] [NumberField K]
    (residual : ∀ A : ℝ, 1 < A → withEpsilon K 9 (fivefoldRankTwoResidual A)) :
    withEpsilon K 9 (fun F _ ↦ effective F = 7) := by
  classical
  obtain ⟨A,hA,frame⟩ := frames K 9 7
  have ap := zero_lt_one.trans hA
  have allEight : withEpsilon K 8 (fun _ _ ↦ True) := fun ε hε ↦
    cubicEstimate_of_variety (d := 6) (six K 7 ε hε)
  have small := shortRankSeven_count quotient K 1 8 (by decide) 1 (by norm_num)
    (allEight.monoFamily fun _ _ _ _ ↦ trivial)
  have linear := linearQuotientBox_count boxes lattice lin K 9 0 2 6 (by decide) (by decide)
    (A*A) (A^6*A^(13/5:ℝ)) (by positivity)
  have easy := (strong K 9).union ((nonnormal K 9).union (small.union
    (linear.union (fivefoldRankTwo_rectangularCount rect five lattice K A hA))))
  intro η hη
  have binaryCount := (fivefoldRankTwo_regularBinaryCount boxes lattice K A hA).union
    (fivefoldRankTwo_squareCount boxes lattice lin K A hA)
  obtain ⟨C,hC,count⟩ := (easy.union (binaryCount.union (residual A hA))) η hη
  refine ⟨C,hC,?_⟩
  intro F geo B hB rank
  have bo : 1 ≤ B := by linarith
  apply count F geo B hB
  by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
  · exact Or.inl (Or.inl ⟨by decide,high⟩)
  by_cases bad : singularCodim F 1
  · exact Or.inl (Or.inr (Or.inl ⟨by decide,Or.inl bad⟩))
  obtain ⟨G,w,L,onto,values,weights,vertex,box⟩ := frame F geo rank
  by_cases short : relMinimum (LinearMap.ker L) 1 ≤ B
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rank,G,L,onto,values,by simpa using short⟩)))
  have long := lt_of_not_ge short
  by_cases affordable : ∃ p : Fin 7, G.degreeOf p = 1 ∧ (∑ i ∈ Finset.univ.erase p, w i) ≤ 13/5
  · obtain ⟨p,degree,budget⟩ := affordable
    have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨G,L,p,_,onto,values,degree,by omega,long.le,box B bo,?_⟩))))
    exact weightedLinearQuotientWidths p w hA.le (Height.one_le_mulHeight _) bo (by norm_num)
      (by norm_num) weights.1 (le_of_not_ge high) budget (by norm_num : (19/25:ℝ)*(13/5) ≤ (2:ℕ))
  let p := Tuple.sort w 0
  by_cases rectangular : (∑ i, w i)-2*w p ≤ 13/5
  · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_of_not_ge high,G,w,L,p,onto,values,
      weights.1,long.le,box,?_,rectangular⟩))))
    intro i
    have h := Tuple.monotone_sort w (Fin.zero_le ((Tuple.sort w).symm i))
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,p] using h
  have pricey (j) (hj : G.degreeOf j = 1) : 13/5 < ∑ i ∈ Finset.univ.erase j, w i :=
    lt_of_not_ge (fun le ↦ affordable ⟨j,hj,le⟩)
  have geoG := surjectiveQuotient_geoForm L onto geo values
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rank
  have cases := sevenVariable_residualClassify geoG.1 rankG weights (lt_of_not_ge rectangular) pricey
  let σ := Tuple.sort w
  rcases cases with ⟨light,_,degree,_,binary⟩ | heavy
  · have allLight (i) : 0 ≤ w i ∧ w i ≤ 1/2 := by
      have le := Tuple.monotone_sort w (Fin.le_last (σ.symm i))
      exact ⟨(weights.1 i).1,(show w i ≤ w (σ 6) by simpa [σ,Function.comp_def] using le).trans light⟩
    obtain ⟨q,dq,hom,model⟩ := cubicBinaryBlock_coefficients G σ geoG.1.totalDegree_le binary
    have pivot := binaryBlock_square_ne_zero model degree
    by_cases hd : affineBinaryDiscriminant q = 0
    · exact Or.inr (Or.inl (Or.inr ⟨rank,le_of_not_ge high,G,w,L,onto,values,weights,light,box,long.le,
        q,hom geoG.1,model,pivot,hd⟩))
    · have hm := fivefoldBinaryCritical_ne_zero geo bad G L onto values σ q model pivot hd
      exact Or.inr (Or.inl (Or.inl ⟨le_of_not_ge high,G,w,L,onto,values,allLight,long.le,box,
        regularBinaryChart_of_model G σ rankG q dq model pivot hd hm⟩))
  · exact Or.inr (Or.inr ⟨rank,bad,lt_of_not_ge high,G,w,L,onto,values,weights,vertex,box,long,
      lt_of_not_ge rectangular,pricey,heavy⟩)

/-- The remaining local assertion is always invoked at the new equation's
own height, even when the original vertex has arbitrarily large rank. -/
theorem fivefoldBase_of_rankTwoResidual (strong : Claim.strongCoefficientCutoff)
    (coarse : Claim.coarseCoefficientCutoff) (lower : Claim.basesThroughFour) (five : Claim.cubicFivefolds)
    (six : Claim.cubicSixfolds) (quotient : Claim.shortVertexQuotient) (lin : Claim.resultantCount)
    (rect : Claim.rectangularCone) (frames : Claim.quotientMonomials) (lattice : Claim.latticeMinima)
    (boxes : Claim.boxesAndGrid) (nonnormal : Claim.nonnormalOrPlaneCubicBase)
    (residual : ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 1 < A →
      withEpsilon K 9 (fivefoldRankTwoResidual A)) : Claim.fivefoldBase := by
  intro K _ _ n
  by_cases small : n < 7
  · exact (lower K n).monoFamily fun _ _ _ h ↦ by have := h.1; omega
  by_cases seven : n = 7
  · subst n
    have all : withEpsilon K 7 (fun _ _ ↦ True) := fun η hη ↦ cubicEstimate_of_variety (d := 5) (five K 6 η hη)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  by_cases eight : n = 8
  · subst n
    have all : withEpsilon K 8 (fun _ _ ↦ True) := fun η hη ↦ cubicEstimate_of_variety (d := 6) (six K 7 η hη)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  have nine := fivefoldRankTwo_of_residual strong nonnormal quotient frames boxes lattice lin rect five six K (residual K)
  by_cases eq : n = 9
  · subst n
    exact ((lower K 9).union nine).monoFamily fun F _ _ h ↦ by
      have rank := h.2
      exact (show effective F ≤ 6 ∨ effective F = 7 by omega)
  obtain ⟨a,rfl⟩ : ∃ a, n = (a+1)+9 := ⟨n-10,by omega⟩
  have threshold : 6-3*Real.sqrt 3 < 5/6 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (31/18:ℝ)^2 < 3)]
  have low := fivefoldBase_largeRankLow quotient frames boxes lattice lin K a nine
  apply ((lower K _).union ((nonnormal K _).union ((coarse K _ (5/6) threshold).union low))).monoFamily
  rintro F B _ ⟨_,rank⟩
  by_cases smaller : effective F ≤ 6
  · exact Or.inl smaller
  by_cases singular : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl singular⟩)
  by_cases high : B^(5/6:ℝ) ≤ coeffHeight F
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,singular,high⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,le_of_not_ge high⟩))

end DimensionGrowth
