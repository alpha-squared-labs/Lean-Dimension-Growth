/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts

/-! The price and the section-invariance criterion of the lightest rows of
an arithmetic quotient frame, in arbitrary ambient and quotient dimensions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def sortedRows {K : Type} [Field K] {n s : ℕ} (L : Vec K n →ₗ[K] Vec K s) (w : Vec ℝ s)
    (m : ℕ) (hm : m<s) : Vec K n →ₗ[K] Vec K m :=
  LinearMap.pi fun i ↦ (LinearMap.proj ((Tuple.sort w) ⟨i.val,i.isLt.trans hm⟩)).comp L

theorem sortedRows_surjective {K : Type} [Field K] {n s : ℕ} (L : Vec K n →ₗ[K] Vec K s) (w : Vec ℝ s)
    (m : ℕ) (hm : m<s) (sur : Function.Surjective L) : Function.Surjective (sortedRows L w m hm) := by
  classical
  intro y
  let σ := Tuple.sort w
  obtain ⟨x,hx⟩ := sur ((fun i : Fin s ↦ if h : i.val<m then y ⟨i.val,h⟩ else 0) ∘ σ.symm)
  exact ⟨x,funext fun i ↦ by simp [sortedRows,hx,σ,i.isLt]⟩

theorem sortedRows_ker_price (K : Type) [Field K] [NumberField K] (n s m : ℕ) (hm : m<s)
    (A d : ℝ) (unit : 1≤A) (hd : 0≤d) : ∃ D≥(1:ℝ),∀ (F : Poly K n) (L : Vec K n →ₗ[K] Vec K s)
      (w : Vec ℝ s),Function.Surjective L →
      (∀ B≥(1:ℝ),L '' integralBox K n B⊆rectBox (fun i ↦ A*B*(A*coeffHeight F)^(w i))) →
      (∑ i : Fin m,w (Tuple.sort w ⟨i.val,i.isLt.trans hm⟩))≤d →
      let Z := sortedRows L w m hm
      finrank K Z.ker+m=n ∧ planeHeight Z.ker≤D*(coeffHeight F)^d := by
  classical
  obtain ⟨c,hc,height⟩ := commonKernel_height_le_widths K n
  refine ⟨c*(A^m*A^d),one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ unit) (Real.one_le_rpow unit hd)),?_⟩
  intro F L w sur box cost
  let σ := Tuple.sort w
  let Z := sortedRows L w m hm
  have onto := sortedRows_surjective L w m hm sur
  have dim := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  refine ⟨(Nat.add_comm (finrank K Z.ker) m).trans dim,?_⟩
  let T (i : Fin m) := A*(A*coeffHeight F)^(w (σ ⟨i.val,i.isLt.trans hm⟩))
  let N := Z.toMatrix'
  have ontoMatrix : Function.Surjective N.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,(Z.toMatrix'_mulVec x).trans hx⟩
  have li : LinearIndependent K N.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,N.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp ontoMatrix])
  have row (i : Fin m) (j : Fin n) : integralWidth (N.row i j) (T i) := by
    have basis : Pi.single j (1:K)∈integralBox K n 1 := by
      constructor
      · intro l; by_cases e : l=j <;> simp [e,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
      · intro l v; by_cases e : l=j <;> simp [e,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
    change integralWidth (L (Pi.single j 1) (σ ⟨i.val,i.isLt.trans hm⟩)) _
    simpa only [mul_one] using box 1 le_rfl ⟨_,basis,rfl⟩ (σ ⟨i.val,i.isLt.trans hm⟩)
  have ht := height m N.row T li (fun i ↦ ⟨fun j ↦ (row i j).1,fun j ↦ (row i j).2⟩)
  change planeHeight Z.toMatrix'.mulVecLin.ker≤_ at ht
  rw [LinearMap.mulVecLin_toMatrix'] at ht
  have hp : 1≤coeffHeight F := Height.one_le_mulHeight _
  have ah := one_le_mul_of_one_le_of_one_le unit hp
  apply ht.trans
  simp only [T,Finset.prod_mul_distrib,Fin.prod_const]
  rw [←Real.rpow_sum_of_pos (zero_lt_one.trans_le ah)]
  calc c*(A^m*(A*coeffHeight F)^(∑ i : Fin m,w (σ ⟨i.val,i.isLt.trans hm⟩)))
       ≤ c*(A^m*(A*coeffHeight F)^d) := by gcongr
     _ = _ := by rw [Real.mul_rpow (zero_le_one.trans unit) (zero_le_one.trans hp)]; ring


/-- The hyperplane cut by the least weight is invariant under the kernel
of the first m rows when a heavier variable cannot coexist with two
coordinates from that hyperplane. -/
theorem sortedRows_invariantSection {K : Type} [Field K] [NumberField K] {n s m : ℕ}
    (hm : m<s+2) (pos : 0<m) (F : Poly K n) (G : Poly K (s+2)) (w : Vec ℝ (s+2))
    (L : Vec K n →ₗ[K] Vec K (s+2)) (sur : Function.Surjective L) (geo : geoForm 3 F)
    (values : ∀ x,eval x F=eval (L x) G) (weights : normalWeights G w)
    (heavy : 1<2*w (Tuple.sort w 1)+w (Tuple.sort w ⟨m,hm⟩)) :
    let h : Dual K (Vec K n) := (LinearMap.proj (Tuple.sort w 0)).comp L
    invariantSection F h.ker (sortedRows L w m hm).ker := by
  classical
  have hom := (surjectiveQuotient_geoForm L sur geo values).1
  let σ := Tuple.sort w
  let u := w ∘ σ
  let Z := sortedRows L w m hm
  let h : Dual K (Vec K n) := (LinearMap.proj (σ 0)).comp L
  have hn : h≠0 := by
    intro hz
    obtain ⟨x,hx⟩ := sur (Pi.single (σ 0) 1)
    have bad := LinearMap.congr_fun hz x
    simp [h,hx] at bad
  refine ⟨by simpa only [finrank_fin_fun] using Dual.finrank_ker_add_one_of_ne_zero hn,
    fun x hx ↦ congrFun (show Z x=0 from hx) ⟨0,pos⟩,?_⟩
  intro x xH v vE
  have sx : supportedAtWeight w (u 1) (L x) := by
    apply sortedWeight_support
    intro i lo
    have z : i=0 := by change i.val<1 at lo;exact Fin.ext (show i.val=0 by omega)
    exact z ▸ (show L x (σ 0)=0 from xH)
  have sv : supportedAtWeight w (u ⟨m,hm⟩) (L v) := by
    apply sortedWeight_support
    intro i lo
    exact congrFun (show Z v=0 from vE) ⟨i.val,lo⟩
  have order : u 1≤u ⟨m,hm⟩ := Tuple.monotone_sort w (show (1:Fin (s+2))≤⟨m,hm⟩ from pos)
  change 1<2*u 1+u ⟨m,hm⟩ at heavy
  rw [values,values,map_add,cubic_add_polars hom,weightedCubic_vanish hom weights sv (by linarith only [heavy,order]),
    eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient]
  change eval (L x) G+0+(L v) ⬝ᵥ gradientAt G (L x)+(L x) ⬝ᵥ gradientAt G (L v)=eval (L x) G
  rw [weightedPolar_vanish hom weights sv sx (by linarith only [heavy]),
    weightedPolar_vanish hom weights sx sv (by linarith only [heavy,order])];ring

end DimensionGrowth
