/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
import Mathlib.Algebra.MvPolynomial.Funext
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts

/-! On the original integral box, a displacement of positive cubic Hessian
rank cuts the equal-value locus properly. This gives the estimates for the
opposite scalars of ranks one and two in the count using smooth cubic slices. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem oppositeDifference_ne_zero {k : Type} [Field k] [Infinite k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (h : Vec k n) (positive : 0<(hessian F h).rank) :
    affineTranslate h F-F≠0 := by
  intro zero
  have same (x : Vec k n) : eval (x+h) F=eval x F := by
    rw [←affineTranslate_eval,sub_eq_zero.mp zero]
  have polarZero : polar F h=0 := MvPolynomial.funext fun x ↦
    (translationOnSubspace_polar hom ⊤ h (fun v _ ↦ same v) x Submodule.mem_top).trans (map_zero _).symm
  have hessZero : hessian F h=0 := by
    rw [←cubicHessianMap_apply hom]
    change quadricHessian k n (polar F h)=0
    rw [polarZero,map_zero]
  simp only [hessZero,Matrix.rank_zero,lt_self_iff_false] at positive

/-- The count is uniform up to the explicit coordinate injectivity threshold.
It applies to a cubic over the residue field even when no lift is specified. -/
theorem smoothBlockOpposite_equalBox (K : Type) [Field K] [NumberField K] (n : ℕ)
    (A : ℝ) (hA : 1≤A) : ∃ C ≥ (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal],
      (2:ℝ)^finrank ℚ K*(A*B)<Q.absNorm →
      letI := Ideal.Quotient.field Q
      ∀ (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 → ∀ h : Vec (𝓞 K) n,
      let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
      0<(hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank →
      CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (A*B)) ∧ eval (red (x+h)) F=eval (red x) F}
        (C*B^(n-1)) := by
  let D := (3:ℝ)^finrank ℚ K*A
  have dp : 0≤D := mul_nonneg (by positivity) (zero_le_one.trans hA)
  refine ⟨(n:ℝ)*3*D^(n-1),by positivity,?_⟩
  intro B one Q _ apart
  let _ := Ideal.Quotient.field Q
  intro F hom h red rank
  let k := 𝓞 K ⧸ Q
  let ι := algebraMap k (Alg k)
  let ρ := ι.comp (Ideal.Quotient.mk Q)
  let z (x : Vec (𝓞 K) n) := extendVec ι (red x)
  let P := affineTranslate (z h) (geometric F)-geometric F
  have nonzero : P≠0 := oppositeDifference_ne_zero (hom.map ι) _ rank
  have degree : P.totalDegree≤3 := (totalDegree_sub ..).trans
    (max_le ((affineTranslate_degree ..).le.trans (hom.map ι).totalDegree_le) (hom.map ι).totalDegree_le)
  have bo := zero_le_one.trans one
  have wo := one_le_mul_of_one_le_of_one_le hA one
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) (A*B)} (D*B) := by
    simpa [D,max_eq_right wo,←mul_assoc] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (A*B) (zero_le_one.trans wo)
  let T := side.1.toFinset
  let G := T.image ρ
  let Z := {u | eval u P=0} ∩ gridSet (fun _ ↦ G)
  have count : Z.ncard≤n*(3*G.card^(n-1)) := (hypersurfaceGrid_card P nonzero (fun _ ↦ G)).trans <| calc
    _ ≤ ∑ _i : Fin n,3*G.card^(n-1) := Finset.sum_le_sum fun i _ ↦ by
      simp only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ ((degreeOf_le_totalDegree ..).trans degree)
    _ = _ := by simp
  have finite : Z.Finite := (Fintype.piFinset (fun _ : Fin n ↦ G)).finite_toSet.subset
    (fun x hx ↦ Fintype.mem_piFinset.mpr hx.2)
  let S := {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (A*B)) ∧ eval (red (x+h)) F=eval (red x) F}
  have mapped : Set.MapsTo z S Z := by
    rintro x ⟨box,eq⟩
    have add : z (x+h)=z x+z h := funext fun i ↦ ρ.map_add .. 
    have val (y) : ι (eval (red y) F)=eval (z y) (geometric F) := MvPolynomial.map_eval .. 
    refine ⟨?_,fun i ↦ Finset.mem_image_of_mem ρ (side.1.mem_toFinset.mpr (box i))⟩
    change eval (z x) P=0
    rw [show P=_ from rfl,map_sub,affineTranslate_eval,←add,←val,←val,eq,sub_self]
  have inj : Set.InjOn z S := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) Q 0 (zero_le_one.trans wo)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using apart)
    · exact ⟨Submodule.mem_top,hx.1 i⟩
    · exact ⟨Submodule.mem_top,hy.1 i⟩
    · exact ι.injective (congrFun eq i)
  have gcard : (G.card:ℝ)≤D*B := (Nat.cast_le.mpr Finset.card_image_le).trans
    (by simpa only [T,←Set.ncard_eq_toFinset_card] using side.2)
  refine ⟨Set.Finite.of_injOn mapped inj finite,(Nat.cast_le.mpr
    ((Set.ncard_le_ncard_of_injOn z mapped inj finite).trans count)).trans ?_⟩
  push_cast
  calc
    (n:ℝ)*(3*(G.card:ℝ)^(n-1)) ≤ n*(3*(D*B)^(n-1)) := by gcongr
    _ = _ := by rw [mul_pow];ring

/-- For every complex weight of modulus at most one in the prescribed box,
the full opposite kernel is O(B^(n-1)/N(Q)). The support need only be
specified at the first endpoint. -/
theorem smoothBlockOpposite_lowRank (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 1≤n)
    (A : ℝ) (hA : 1≤A) : ∃ C ≥ (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal],
      (2:ℝ)^finrank ℚ K*(A*B)<Q.absNorm →
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 → ∀ h : Vec (𝓞 K) n,
      let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
      0<(hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank →
      ∀ W : Vec (𝓞 K) n → ℂ, (∀ x, ‖W x‖≤1) →
      (∀ x, W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      let term := fun x ↦ W x*(oppositePhysicalKernel F (red h) (red x):ℂ)
      Summable term ∧ ‖∑' x,term x‖≤C*B^(n-1)/Q.absNorm := by
  obtain ⟨c,cp,equalBox⟩ := smoothBlockOpposite_equalBox K n A hA
  let D := ((3:ℝ)^finrank ℚ K*A)^n
  have dp : 0≤D := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hA)) _
  refine ⟨c+D,add_nonneg cp dp,?_⟩
  intro B one Q _ apart
  let _ := Ideal.Quotient.field Q
  intro _ F hom h red rank W unit inside term
  let q : ℝ := Q.absNorm
  let μ := q⁻¹
  have bp := zero_lt_one.trans_le one
  have big : B≤q := calc
    B ≤ A*B := le_mul_of_one_le_left bp.le hA
    _ ≤ (2:ℝ)^finrank ℚ K*(A*B) := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hA) bp.le) (one_le_pow₀ (by norm_num))
    _ ≤ q := apart.le
  have qp := bp.trans_le big
  have mp : 0≤μ := inv_nonneg.mpr qp.le
  have cast : (Fintype.card (𝓞 K ⧸ Q):ℝ)=q := by
    change _=(Q.absNorm:ℝ); rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  obtain ⟨J,mem,card⟩ := cutoffGrid (K:=K) n one hA
  let level (x) := eval (red (x+h)) F=eval (red x) F
  let E := J.filter level
  have support (x) (away : x∉J) : term x=0 := by
    have : W x=0 := by by_contra hit; exact away ((mem x).mpr (inside x hit))
    simp [term,this]
  have sum : Summable term := summable_of_hasFiniteSupport (J.finite_toSet.subset fun x ne ↦
    by by_contra away; exact ne (support x away))
  have ec : (E.card:ℝ)≤c*B^(n-1) := by
    have bound := (equalBox B one Q apart F hom h rank).subset (S:=(E:Set _)) (fun x hx ↦ by
      obtain ⟨hj,eq⟩ := Finset.mem_filter.mp hx
      exact ⟨(mem x).mp hj,eq⟩)
    simpa only [Set.ncard_coe_finset] using bound.2
  have add (x y : Vec (𝓞 K) n) : red (x+y)=red x+red y := funext fun i ↦ (Ideal.Quotient.mk Q).map_add ..
  have point (x) : ‖term x‖≤(if level x then μ else 0)+μ^2 := by
    have realKernel : oppositePhysicalKernel F (red h) (red x)=(if level x then μ else 0)-μ^2 := by
      simp only [oppositePhysicalKernel,←add,cast,μ,level]
    rw [show term x=W x*(oppositePhysicalKernel F (red h) (red x):ℂ) from rfl,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,realKernel]
    apply (mul_le_of_le_one_left (abs_nonneg _) (unit x)).trans
    have np : 0≤(if level x then μ else 0) := by split <;> positivity
    exact (abs_sub _ _).trans_eq (congrArg₂ (·+·) (abs_of_nonneg np) (abs_of_nonneg (sq_nonneg μ)))
  have save : B^n*μ^2≤B^(n-1)*μ := by
    have eq : B^n=B^(n-1)*B := by rw [←pow_succ,Nat.sub_add_cancel hn]
    rw [eq]
    have bq : B*μ≤1 := by simpa only [μ,←div_eq_mul_inv] using (div_le_one qp).mpr big
    calc _ = (B*μ)*(B^(n-1)*μ) := by ring
         _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (pow_nonneg bp.le _) mp) bq
  refine ⟨sum,?_⟩
  calc
    _ = ‖∑ x∈J,term x‖ := congrArg norm (tsum_eq_sum support)
    _ ≤ ∑ x∈J, ‖term x‖ := norm_sum_le ..
    _ ≤ ∑ x∈J, ((if level x then μ else 0)+μ^2) := Finset.sum_le_sum fun x _ ↦ point x
    _ = (E.card:ℝ)*μ+(J.card:ℝ)*μ^2 := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ (c*B^(n-1))*μ+(D*B^n)*μ^2 :=
      add_le_add (mul_le_mul_of_nonneg_right ec mp) (mul_le_mul_of_nonneg_right card (sq_nonneg μ))
    _ ≤ (c+D)*B^(n-1)/Q.absNorm := by
      rw [mul_assoc D]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left save dp) _).trans_eq (by dsimp only [μ,q];ring)

end DimensionGrowth
