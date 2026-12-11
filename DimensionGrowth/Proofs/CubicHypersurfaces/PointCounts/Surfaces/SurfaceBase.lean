/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexSubspaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldReduction

/-! Cones over cubic surfaces in the original relative projective height (the count for cones over
cubic surfaces). -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Remove exactly r short kernel directions without changing the original
input coordinates or the equation on their quotient. -/
theorem shortQuotient_of_minimum {K : Type} [Field K] [NumberField K] {r m s : ℕ}
    (L : Vec K (r+m) →ₗ[K] Vec K s) (G : Poly K s) (rank : r ≤ finrank K (LinearMap.ker L))
    {T : ℝ} (pos : 0 ≤ T) (short : relMinimum (LinearMap.ker L) r ≤ T) :
    ∃ (P : Poly K m) (Q : Vec K (r+m) →ₗ[K] Vec K m), Function.Surjective Q ∧
      (∀ x, eval (L x) G = eval (Q x) P) ∧ relMinimum (LinearMap.ker Q) r ≤ 2*T := by
  classical
  obtain ⟨U, inside, size, bound⟩ := shortVertexSubspace_of_minimum (LinearMap.ker L) rank pos short
  have qdim := U.finrank_quotient_add_finrank
  rw [size, finrank_fin_fun] at qdim
  let e := (finBasisOfFinrankEq K (Vec K (r+m) ⧸ U) (by omega :
    finrank K (Vec K (r+m) ⧸ U) = m)).equivFun
  let Q := e.toLinearMap.comp U.mkQ
  let f := (U.liftQ L inside).comp e.symm.toLinearMap
  have ker : LinearMap.ker Q = U := by
    ext x
    change e (U.mkQ x) = 0 ↔ x ∈ U
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  refine ⟨linearPullback f G, Q, e.surjective.comp U.mkQ_surjective, ?_, ker ▸ bound⟩
  intro x
  rw [eval_linearPullback]
  change eval (L x) G = eval ((U.liftQ L inside) (e.symm (e (U.mkQ x)))) G
  rw [e.symm_apply_apply]
  rfl

/-- Remove all but one kernel direction when the penultimate minimum is at most T. -/
theorem shortQuotient_of_penultimate {K : Type} [Field K] [NumberField K] {a s : ℕ}
    (L : Vec K ((a+1)+(s+1)) →ₗ[K] Vec K s) (G : Poly K s) (rank : finrank K (LinearMap.ker L) = a+2)
    {T : ℝ} (pos : 0 ≤ T) (short : relMinimum (LinearMap.ker L) (a+1) ≤ T) :
    ∃ (P : Poly K (s+1)) (Q : Vec K ((a+1)+(s+1)) →ₗ[K] Vec K (s+1)), Function.Surjective Q ∧
      (∀ x, eval (L x) G = eval (Q x) P) ∧ relMinimum (LinearMap.ker Q) (a+1) ≤ 2*T :=
  shortQuotient_of_minimum L G (by omega) pos short

/-- A product of kernel minima at most T² suffices for the same short quotient. -/
theorem shortQuotient_of_minimaProduct {K : Type} [Field K] [NumberField K] {a s : ℕ}
    (L : Vec K ((a+1)+(s+1)) →ₗ[K] Vec K s) (onto : Function.Surjective L) (G : Poly K s)
    {T : ℝ} (pos : 0 ≤ T)
    (product : (∏ i : Fin (finrank K (LinearMap.ker L)), relMinimum (LinearMap.ker L) (i.val+1)) ≤ T^2) :
    ∃ (P : Poly K (s+1)) (Q : Vec K ((a+1)+(s+1)) →ₗ[K] Vec K (s+1)), Function.Surjective Q ∧
      (∀ x, eval (L x) G = eval (Q x) P) ∧ relMinimum (LinearMap.ker Q) (a+1) ≤ 2*T := by
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at dim
  have rank : finrank K (LinearMap.ker L) = a+2 := by omega
  exact shortQuotient_of_penultimate L G rank pos (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) pos
    ((penultimateMinimum_sq _ rank).trans product))

/-- Below coefficient height B, in at least six variables one can leave
exactly five quotient coordinates and divide by uniformly short directions. -/
theorem surfaceBase_shortQuotient (frames : Claim.quotientMonomials) (lattices : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (a : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (F : Poly K ((a+1)+5)), geoForm 3 F → effective F = 4 →
      ∀ B : ℝ, 1 ≤ B → coeffHeight F ≤ B →
      ∃ (P : Poly K 5) (L : Vec K ((a+1)+5) →ₗ[K] Vec K 5), Function.Surjective L ∧
        (∀ x, eval x F = eval (L x) P) ∧ relMinimum (LinearMap.ker L) (a+1) ≤ M*B := by
  classical
  obtain ⟨A, hA, frame⟩ := frames K ((a+1)+5) 4
  obtain ⟨c, hc, minima⟩ := lattices K ((a+1)+5)
  let D := Real.sqrt (c*A^3)
  have pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  refine ⟨2*D, by positivity, ?_⟩
  intro F geo rank B unit low
  obtain ⟨G,w,hw⟩ := frame F geo rank
  obtain ⟨L,onto,values,height⟩ := quaternaryQuotient_vertexHeight hA.le geo.1 rank hw
  have product : (∏ i : Fin (finrank K (LinearMap.ker L)), relMinimum (LinearMap.ker L) (i.val+1)) ≤ (D*B)^2 := calc
    _ ≤ c * planeHeight (LinearMap.ker L) := (minima _).2.1
    _ ≤ c * (A^3 * (coeffHeight F)^2) := mul_le_mul_of_nonneg_left height (zero_le_one.trans hc)
    _ ≤ c * (A^3 * B^2) := by
      gcongr
      exact zero_le_one.trans (Height.one_le_mulHeight _)
    _ = (D*B)^2 := by rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c*A^3)]; ring
  obtain ⟨P, Q, ontoQ, factors, bound⟩ := shortQuotient_of_minimaProduct (a := a) (s := 4) L onto G
    (mul_nonneg pos.le (zero_le_one.trans unit)) product
  exact ⟨P, Q, ontoQ, fun x ↦ (values x).trans (factors x), by rwa [mul_assoc]⟩

/-- The count for cones over cubic surfaces uses the threefold bound for the five-variable
quotient in every linear coordinate system. -/
theorem surfaceBase_of_shortQuotient : Inference.surfaceBase := by
  intro nonnormal coarse quotient surfaces threefolds lattices frames K _ _ n
  by_cases small : n < 4
  · exact (nonnormal K n).monoFamily (fun _ _ _ h ↦ by omega)
  by_cases four : n = 4
  · subst n
    have all : withEpsilon K 4 (fun _ _ ↦ True) := fun ε hε ↦
      cubicEstimate_of_variety (d := 2) ((surfaces K 3).raiseExponent hε.le)
    exact all.monoFamily (fun _ _ _ _ ↦ trivial)
  have allFive : withEpsilon K 5 (fun _ _ ↦ True) := fun ε hε ↦
    cubicEstimate_of_variety (d := 3) (threefolds K 4 ε hε)
  by_cases five : n = 5
  · subst n
    exact allFive.monoFamily (fun _ _ _ _ ↦ trivial)
  obtain ⟨a, rfl⟩ : ∃ a, n = (a+1)+5 := ⟨n-6, by omega⟩
  obtain ⟨M, pos, short⟩ := surfaceBase_shortQuotient frames lattices K a
  have divide := quotient K (a+1) 5 (by decide) (fun _ ↦ True) M pos
    (allFive.monoFamily (fun _ _ _ _ ↦ trivial))
  have threshold : 6 - 3*Real.sqrt 3 < 1 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (5/3:ℝ)^2 < 3)]
  intro ε hε
  obtain ⟨C,hC,count⟩ := ((nonnormal K ((a+1)+5)).union
    ((coarse K ((a+1)+5) 1 threshold).union divide)) ε hε
  refine ⟨C,hC,?_⟩
  intro F hf B hb family
  obtain ⟨c, positive, codim⟩ := cubic_singularCodim_exists hf
  by_cases one : c = 1
  · exact count F hf B hb (Or.inl ⟨by omega, Or.inl (one ▸ codim)⟩)
  by_cases ternary : effective F = 3
  · exact count F hf B hb (Or.inl ⟨by omega, Or.inr ternary⟩)
  obtain ⟨e, dim, eq⟩ := codim
  have regular : ¬singularCodim F 1 := by
    rintro ⟨e',dim',eq'⟩
    have same : e = e' := by exact_mod_cast dim.symm.trans dim'
    omega
  by_cases high : B ≤ coeffHeight F
  · exact count F hf B hb (Or.inr (Or.inl ⟨family.1, regular, by simpa using high⟩))
  have lower := cubic_variables_le_rank_add_singularDimension (hf.1.map _) (dimAtMost_of_affineDim_le (d := e) _ dim.le)
  rw [effective_baseChange (E := Alg K) F] at lower
  have rank : effective F = 4 := by have := family.2; omega
  obtain ⟨G,L,onto,values,bound⟩ := short F hf rank B (by linarith) (le_of_not_ge high)
  exact count F hf B hb (Or.inr (Or.inr ⟨G,L,trivial,onto,values,bound⟩))

end DimensionGrowth
