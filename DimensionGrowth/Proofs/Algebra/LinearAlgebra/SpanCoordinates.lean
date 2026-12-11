/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Passing to coordinates in the linear span of a geometric cone. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Pull a polynomial back through a rectangular linear map in the original
coordinates. -/
@[expose] def linearPullback {k : Type*} [Field k] {m n : ℕ}
    (L : Vec k m →ₗ[k] Vec k n) : Poly k n →ₐ[k] Poly k m :=
  aeval (fun i ↦ linForm (L.toMatrix' i))

theorem eval_linearPullback {k : Type*} [Field k] {m n : ℕ} (L : Vec k m →ₗ[k] Vec k n)
    (x : Vec k m) (g : Poly k n) : eval x (linearPullback L g) = eval (L x) g := by
  change aeval (R := k) x (aeval _ g) = _
  rw [comp_aeval_apply]
  have h (i : Fin n) : aeval x (linForm (L.toMatrix' i)) = L x i := by
    change eval x _ = _
    simp only [linForm, map_sum, map_mul, eval_C, eval_X]
    exact congrFun (L.toMatrix'_mulVec x) i
  simp_rw [h]
  rfl

theorem homogeneous_linearPullback {k : Type*} [Field k] {m n d : ℕ}
    (L : Vec k m →ₗ[k] Vec k n) {g : Poly k n} (hg : g.IsHomogeneous d) :
    (linearPullback L g).IsHomogeneous d := by
  simpa only [linearPullback, one_mul] using hg.aeval (fun i ↦ linForm (L.toMatrix' i))
    (fun i ↦ IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X (L.toMatrix' i j) j)

/-- Inverse linear maps on the two sets give inverse pullbacks on their
coordinate rings, whether or not the sets are Zariski closed. -/
theorem linearImage_dimension_le {k : Type*} [Field k] {m n : ℕ} (S : Set (Vec k n))
    (T : Set (Vec k m)) (L : Vec k m →ₗ[k] Vec k n) (J : Vec k n →ₗ[k] Vec k m)
    (hL : ∀ x ∈ T, L x ∈ S) (hJL : ∀ x ∈ T, J (L x) = x) : affineDim T ≤ affineDim S := by
  let I := vanishingIdeal k S
  let V := vanishingIdeal k T
  let q := Ideal.Quotient.mk V
  let f := q.comp (linearPullback L).toRingHom
  have well (g : Poly k n) (hg : g ∈ I) : f g = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    change eval x (linearPullback L g) = 0
    rw [eval_linearPullback]
    exact hg _ (hL x hx)
  let pull := Ideal.Quotient.lift I f well
  apply ringKrullDim_le_of_surjective pull
  intro z
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk I (linearPullback J g), ?_⟩
  apply Ideal.Quotient.eq.mpr
  intro x hx
  change eval x (linearPullback L (linearPullback J g) - g) = 0
  rw [map_sub, eval_linearPullback, eval_linearPullback, hJL x hx, sub_self]

/-- A basis of the span and a linear left inverse identify the locus with
a spanning set in affine space of the actual rank. -/
theorem spanCoordinates {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) :
    let U := Submodule.span k S
    let s := Module.finrank k U
    ∃ (L : Vec k s →ₗ[k] Vec k n) (J : Vec k n →ₗ[k] Vec k s),
      (∀ x, J (L x) = x) ∧ LinearMap.range L = U ∧
      L '' (L ⁻¹' S) = S ∧ Submodule.span k (L ⁻¹' S) = ⊤ ∧ affineDim (L ⁻¹' S) = affineDim S := by
  classical
  let U := Submodule.span k S
  let s := Module.finrank k U
  let E := (Module.finBasis k U).equivFun.symm
  let L := U.subtype.comp E.toLinearMap
  obtain ⟨J,hJ⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (U.subtype_injective.comp E.injective))
  have inv (x) : J (L x) = x := DFunLike.congr_fun hJ x
  have rangeL : LinearMap.range L = U := by
    rw [show L = U.subtype.comp E.toLinearMap from rfl, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr E.surjective), Submodule.range_subtype]
  have image : L '' (L ⁻¹' S) = S := Set.image_preimage_eq_of_subset (fun x hx ↦
    show x ∈ LinearMap.range L by rw [rangeL]; exact Submodule.subset_span hx)
  have left (x) (hx : x ∈ S) : L (J x) = x := by
    obtain ⟨y,_,rfl⟩ := image ▸ hx
    rw [inv]
  have span : Submodule.span k (L ⁻¹' S) = ⊤ := by
    apply top_unique
    intro x _
    have hx : L x ∈ (Submodule.span k (L ⁻¹' S)).map L := by
      rw [Submodule.map_span, image]
      exact Subtype.property (E x)
    obtain ⟨y, hy, he⟩ := hx
    exact (Function.LeftInverse.injective inv he) ▸ hy
  refine ⟨L,J,inv,rangeL,image,span,(linearImage_dimension_le S _ L J
    (fun _ hx ↦ hx) (fun x _ ↦ inv x)).antisymm ?_⟩
  exact linearImage_dimension_le _ S J L (fun x hx ↦ by change L (J x) ∈ S; rwa [left x hx]) left

theorem affineDim_univ {k : Type*} [Field k] [Infinite k] (n : ℕ) :
    affineDim (Set.univ : Set (Vec k n)) = n := by
  have h : vanishingIdeal k (Set.univ : Set (Vec k n)) = ⊥ := by
    apply bot_unique
    intro g hg
    exact MvPolynomial.funext fun x ↦ (hg x (Set.mem_univ _)).trans (map_zero _).symm
  rw [affineDim, h, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin]

theorem affineDim_mono {k : Type*} [Field k] {n : ℕ} {S T : Set (Vec k n)} (st : S ⊆ T) :
    affineDim S ≤ affineDim T := ringKrullDim_le_of_surjective
  (Ideal.Quotient.factor (vanishingIdeal_anti_mono st)) (Ideal.Quotient.factor_surjective _)

/-- A proper algebraic subset of affine space has dimension at most n-1. -/
theorem dimension_drop_of_equation {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n))
    (g : Poly k n) (hg : g ≠ 0) (hv : g ∈ vanishingIdeal k S) : affineDim S + 1 ≤ n := by
  have d := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (vanishingIdeal k S))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hg) (Ideal.Quotient.eq_zero_iff_mem.mpr hv)
  simpa only [affineDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] using d

end DimensionGrowth
