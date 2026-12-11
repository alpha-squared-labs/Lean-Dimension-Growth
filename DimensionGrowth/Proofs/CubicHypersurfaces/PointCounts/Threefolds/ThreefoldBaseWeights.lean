/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBase
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! The five-variable weight alternatives for cones over cubic threefolds. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- For a full-rank five-variable cubic the four weights away from a heaviest
coordinate sum to at most two. If that coordinate has weight at most one half,
all five weights sum to at most two. Above one half it occurs at most linearly. -/
theorem quinaryCubic_weightSplit {k : Type} [Field k] {G : Poly k 5} {w : Vec ℝ 5}
    (hom : G.IsHomogeneous 3) (rank : effective G = 5) (weights : normalWeights G w) :
    ∃ p : Fin 5, (∀ i, w i ≤ w p) ∧ (∑ i ∈ Finset.univ.erase p, w i) ≤ 2 ∧
      ((w p ≤ 1/2 ∧ (∑ i, w i) ≤ 2) ∨ (1/2 < w p ∧ G.degreeOf p ≤ 1)) := by
  classical
  let σ := Tuple.sort w
  let p := σ 4
  have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have largest (i) : w i ≤ w p := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, p] using
      sorted (show σ.symm i ≤ (4 : Fin 5) from Fin.le_last _)
  have three : w (σ 0) + w (σ 1) + w (σ 3) ≤ 1 :=
    cubicPartial_weightTriple (m := 3) hom rank weights
  have total : ∑ i, w i = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) + w p := by
    rw [← Equiv.sum_comp σ w, Fin.sum_univ_castSucc, Fin.sum_univ_four]
    rfl
  have erased := Finset.univ.sum_erase_add w (Finset.mem_univ p)
  refine ⟨p, largest, by linarith [(weights.1 (σ 2)).2], ?_⟩
  by_cases light : w p ≤ 1/2
  · exact Or.inl ⟨light, by linarith [largest (σ 2)]⟩
  · refine Or.inr ⟨lt_of_not_ge light, degreeOf_le_iff.mpr fun a ha ↦ ?_⟩
    by_contra! large
    have two : (2:ℝ) ≤ a p := by exact_mod_cast (show 2 ≤ a p from large)
    have term := (Finset.single_le_sum (f := fun i ↦ (a i:ℝ)*w i)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (weights.1 i).1) (Finset.mem_univ p)).trans (weights.2 a ha)
    linarith [mul_le_mul_of_nonneg_right two (weights.1 p).1]

/-- Both alternatives concern the same quotient map as the original integral
image box. The first bounds the actual kernel height. In the second, the
product of the four remaining width factors is at most (A H(F))². -/
theorem quinaryQuotient_weightCases {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {G : Poly K 5} {w : Vec ℝ 5} {A : ℝ} (unit : 1 ≤ A)
    (geo : geoForm 3 F) (rank : effective F = 5) (frame : quotientFrame F A G w) :
    ∃ L : Vec K n →ₗ[K] Vec K 5, Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧
      geoForm 3 G ∧ effective G = 5 ∧ normalWeights G w ∧
      (∀ B ≥ (1:ℝ), L '' (integralBox K n B) ⊆ rectBox (fun i ↦ A*B*(A*coeffHeight F)^(w i))) ∧
      (planeHeight (LinearMap.ker L) ≤ A^3 * (coeffHeight F)^2 ∨
        ∃ p : Fin 5, G.degreeOf p ≤ 1 ∧
          (∏ i ∈ Finset.univ.erase p, (A*coeffHeight F)^(w i)) ≤ (A*coeffHeight F)^2) := by
  classical
  obtain ⟨L, onto, values, weights, height, box⟩ := frame
  have geoG := surjectiveQuotient_geoForm L onto geo values
  have equation : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have rankG : effective G = 5 := (effective_le_variables G).antisymm
    (rank.symm.le.trans ((congrArg effective equation).le.trans (effective_pullback_le_effective L G)))
  obtain ⟨p, _, other, light | heavy⟩ := quinaryCubic_weightSplit geoG.1 rankG weights
  all_goals
    refine ⟨L, onto, values, geoG, rankG, weights, box, ?_⟩
    have base : 1 ≤ A * coeffHeight F := one_le_mul_of_one_le_of_one_le unit (Height.one_le_mulHeight _)
  · left
    calc
      _ ≤ A*(A*coeffHeight F)^(∑ i, w i) := height
      _ ≤ A*(A*coeffHeight F)^(2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le base light.2) (zero_le_one.trans unit)
      _ = _ := by norm_num; ring
  · right
    refine ⟨p, heavy.2, ?_⟩
    rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le base)]
    exact (Real.rpow_le_rpow_of_exponent_le base other).trans_eq (by norm_num)

/-- In each translated, fixed dilation of the original box, the last t
minima have bounded cost and the other a minima cost at most B each. -/
theorem longVertexFibreBounds (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)) (a t : ℕ), finrank K U = a+t →
      ∀ (x : Vec K n) (M B : ℝ), 1 ≤ M → 1 ≤ B → B ≤ relMinimum U (a+1) →
      CardBound (translateSet U x ∩ integralBox K n (M*B)) (C*M^(a+t)*B^a) := by
  obtain ⟨C,hC,minima⟩ := lattice K n
  refine ⟨C,hC,?_⟩
  intro U a t rank x M B hM hB long
  have unit := one_le_mul_of_one_le_of_one_le hM hB
  let width (i : ℕ) := max 1 (M*B/relMinimum U i)
  have head (i : Fin a) : width (i.val+1) ≤ M*B :=
    max_le unit (div_le_self (zero_le_one.trans unit) (relMinimum_one_le U (by omega) (by omega)))
  have tail (j : Fin t) : width (a+j.val+1) ≤ M := by
    have cap := long.trans (relMinimum_mono U (by omega : a+1 ≤ a+j.val+1) (by omega))
    exact max_le hM ((div_le_iff₀ (zero_lt_one.trans_le (hB.trans cap))).mpr
      (mul_le_mul_of_nonneg_left cap (zero_le_one.trans hM)))
  have nonneg (i : ℕ) : 0 ≤ width i := zero_le_one.trans (le_max_left ..)
  have boundHead : (∏ i : Fin a, width (i.val+1)) ≤ (M*B)^a :=
    (Finset.prod_le_prod₀ (fun i _ ↦ nonneg _) (fun i _ ↦ head i)).trans_eq (Fin.prod_const ..)
  have boundTail : (∏ j : Fin t, width (a+j.val+1)) ≤ M^t :=
    (Finset.prod_le_prod₀ (fun j _ ↦ nonneg _) (fun j _ ↦ tail j)).trans_eq (Fin.prod_const ..)
  apply ((minima U).2.2 x (M*B) unit).weaken
  rw [rank,Fin.prod_univ_add]
  change C*((∏ i : Fin a, width (i.val+1))*∏ j : Fin t, width (a+j.val+1)) ≤ _
  calc
    _ ≤ C*((M*B)^a*M^t) := mul_le_mul_of_nonneg_left (mul_le_mul boundHead boundTail
      (Finset.prod_nonneg (fun _ _ ↦ nonneg _)) (pow_nonneg (zero_le_one.trans unit) _)) (zero_le_one.trans hC)
    _ = _ := by rw [mul_pow,pow_add]; ring

/-- The two-long-minimum case in the count for cones over cubic threefolds. -/
theorem twoLongVertexFibreBounds (K : Type) [Field K] [NumberField K] (n : ℕ)
    (lattice : Claim.latticeMinima := latticeMinima) :
    ∃ C ≥ (1 : ℝ), ∀ (U : Submodule K (Vec K n)) (a : ℕ), finrank K U = a+2 →
      ∀ (x : Vec K n) (M B : ℝ), 1 ≤ M → 1 ≤ B → B ≤ relMinimum U (a+1) →
        CardBound (translateSet U x ∩ integralBox K n (M*B)) (C * M^(a+2) * B^a) := by
  obtain ⟨C,hC,bound⟩ := longVertexFibreBounds lattice K n
  exact ⟨C,hC,fun U a ↦ bound U a 2⟩

/-- A short penultimate minimum leaves a six-coordinate quotient, in which
the fourfold theorem applies in every linear coordinate system. -/
theorem threefoldBase_shortMinimumCount (quotient : Claim.shortVertexQuotient)
    (fourfolds : Claim.cubicFourfolds) (K : Type) [Field K] [NumberField K] (a : ℕ)
    (D : ℝ) (hD : 0 < D) : withEpsilon K ((a+1)+6) (fun F B ↦
      ∃ (G : Poly K 5) (L : Vec K ((a+1)+6) →ₗ[K] Vec K 5), Function.Surjective L ∧
        (∀ x, eval x F = eval (L x) G) ∧ relMinimum (LinearMap.ker L) (a+1) ≤ D*B) := by
  have allSix : withEpsilon K 6 (fun _ _ ↦ True) := fun ε hε ↦
    cubicEstimate_of_variety (d := 4) (fourfolds K 5 ε hε)
  intro ε hε
  obtain ⟨C,hC,count⟩ := quotient K (a+1) 6 (by decide) (fun _ ↦ True) (2*D) (by positivity)
    (allSix.monoFamily fun _ _ _ _ ↦ trivial) ε hε
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨G,L,onto,values,short⟩
  apply count F geo B hB
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have rank : finrank K (LinearMap.ker L) = a+2 := by omega
  obtain ⟨P,Q,sur,factors,bound⟩ := shortQuotient_of_penultimate (a := a) (s := 5) L G rank
    (mul_nonneg hD.le (by linarith)) short
  exact ⟨P,Q,trivial,sur,fun x ↦ (values x).trans (factors x),by rwa [mul_assoc]⟩

/-- The residual family in the low-coefficient branch of the count for cones over cubic threefolds.
The vertex has rank a+2, and its last two relative minima exceed B. -/
@[expose] def longLinearThreefoldQuotient {K : Type} [Field K] [NumberField K] (a : ℕ) (A : ℝ) :
    Family K ((a+1)+6) := fun F B ↦
  coeffHeight F ≤ B ∧ ∃ (G : Poly K 5) (w : Vec ℝ 5) (L : Vec K ((a+1)+6) →ₗ[K] Vec K 5) (p : Fin 5),
    Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧ geoForm 3 G ∧ effective G = 5 ∧
    normalWeights G w ∧ B < relMinimum (LinearMap.ker L) (a+1) ∧ G.degreeOf p ≤ 1 ∧
    (∏ i ∈ Finset.univ.erase p, (A*coeffHeight F)^(w i)) ≤ (A*coeffHeight F)^2 ∧
    L '' (integralBox K ((a+1)+6) B) ⊆ rectBox (fun i ↦ A*B*(A*coeffHeight F)^(w i))

/-- Below coefficient height B the entire rank-five family in at least seven
variables reduces to the integral counting problem in the linear coordinate.
The other branch already reaches the required exponent with a uniform constant. -/
theorem threefoldBase_lowHeight_of_linearCount (quotient : Claim.shortVertexQuotient)
    (fourfolds : Claim.cubicFourfolds) (frames : Claim.quotientMonomials)
    (K : Type) [Field K] [NumberField K] (a : ℕ)
    (linearCount : ∀ A : ℝ, 1 < A → withEpsilon K ((a+1)+6) (longLinearThreefoldQuotient a A))
    (lattice : Claim.latticeMinima := latticeMinima) :
    withEpsilon K ((a+1)+6) (fun F B ↦ effective F = 5 ∧ coeffHeight F ≤ B) := by
  obtain ⟨A,hA,frame⟩ := frames K ((a+1)+6) 5
  obtain ⟨c,hc,minima⟩ := lattice K ((a+1)+6)
  let D := Real.sqrt (c*A^3)
  have unit : 1 ≤ D := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hA.le))
  have small := threefoldBase_shortMinimumCount quotient fourfolds K a D (zero_lt_one.trans_le unit)
  intro ε hε
  obtain ⟨C,hC,count⟩ := (small.union (linearCount A hA)) ε hε
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,low⟩
  obtain ⟨G,w,hw⟩ := frame F geo rank
  obtain ⟨L,onto,values,geoG,rankG,weights,box,cases⟩ := quinaryQuotient_weightCases hA.le geo rank hw
  apply count F geo B hB
  by_cases short : relMinimum (LinearMap.ker L) (a+1) ≤ D*B
  · exact Or.inl ⟨G,L,onto,values,short⟩
  · have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at dim
    rcases cases with height | ⟨p,linear,widths⟩
    · have cap : relMinimum (LinearMap.ker L) (a+1)^2 ≤ (D*B)^2 := calc
        _ ≤ _ := penultimateMinimum_sq (LinearMap.ker L) (by omega : finrank K (LinearMap.ker L) = a+2)
        _ ≤ c*planeHeight (LinearMap.ker L) := (minima _).2.1
        _ ≤ c*(A^3*(coeffHeight F)^2) := mul_le_mul_of_nonneg_left height (zero_le_one.trans hc)
        _ ≤ c*(A^3*B^2) := by
          gcongr
          exact (Height.mulHeight_pos _).le
        _ = (D*B)^2 := by rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c*A^3)]; ring
      exact (short (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
        (mul_nonneg (zero_le_one.trans unit) (by linarith)) cap)).elim
    · have long : B < relMinimum (LinearMap.ker L) (a+1) :=
        (le_mul_of_one_le_left (by linarith : 0 ≤ B) unit).trans_lt (lt_of_not_ge short)
      exact Or.inr ⟨low,G,w,L,p,onto,values,geoG,rankG,weights,long,linear,widths,box B (by linarith)⟩

/-- The inference `Inference.threefoldBase`, conditional only on the remaining count for
the long vertex and the linear coordinate. The nonnormal branch is disposed
of before applying the high-coefficient cutoff. -/
theorem threefoldBase_of_linearCount
    (linearCount : Claim.boxesAndGrid → Claim.latticeMinima → Claim.resultantCount →
      ∀ (K : Type) [Field K] [NumberField K] (a : ℕ) (A : ℝ), 1 < A →
      withEpsilon K ((a+1)+6) (longLinearThreefoldQuotient a A)) : Inference.threefoldBase := by
  intro quotient surfaces fourfolds threefolds nonnormal coarse frames boxes lattice lin K _ _ n
  by_cases small : n < 5
  · exact (surfaces K n).monoFamily fun _ _ _ h ↦ by have := h.1; omega
  by_cases five : n = 5
  · subst n
    have all : withEpsilon K 5 (fun _ _ ↦ True) := fun ε hε ↦
      cubicEstimate_of_variety (d := 3) (threefolds K 4 ε hε)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  by_cases six : n = 6
  · subst n
    have all : withEpsilon K 6 (fun _ _ ↦ True) := fun ε hε ↦
      cubicEstimate_of_variety (d := 4) (fourfolds K 5 ε hε)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a, n = (a+1)+6 := ⟨n-7, by omega⟩
  have threshold : 6 - 3*Real.sqrt 3 < 1 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (5/3:ℝ)^2 < 3)]
  have low := threefoldBase_lowHeight_of_linearCount quotient fourfolds frames K a
    (linearCount boxes lattice lin K a) lattice
  have covered := (surfaces K ((a+1)+6)).union ((nonnormal K ((a+1)+6)).union
    ((coarse K ((a+1)+6) 1 threshold).union low))
  apply covered.monoFamily
  rintro F B _ ⟨_,rank⟩
  by_cases lowerRank : effective F ≤ 4
  · exact Or.inl ⟨by omega,lowerRank⟩
  by_cases nonnormalCase : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl nonnormalCase⟩)
  by_cases high : B ≤ coeffHeight F
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,nonnormalCase,by simpa using high⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,le_of_not_ge high⟩))

end DimensionGrowth
