/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Coordinate rings under a surjective linear change of affine space.
The fibre coordinates are free over the coordinate ring of the base set. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

private def cylinderExpansion (k : Type) [Field k] (a m : ℕ) :
    Poly k (a+m) ≃ₐ[k] Poly (Poly k m) a :=
  (renameEquiv k finSumFinEquiv.symm).trans (sumAlgEquiv k (Fin a) (Fin m))

private theorem cylinderExpansion_eval {a : ℕ} (p : Poly k (a+m))
    (t : Vec k a) (y : Vec k m) :
    eval t (MvPolynomial.map (eval y) (cylinderExpansion k a m p)) = eval (Fin.append t y) p := by
  let f := ((eval t).comp (MvPolynomial.map (eval y))).comp (cylinderExpansion k a m).toRingHom
  have eq : f = eval (Fin.append t y) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f,cylinderExpansion]
    · intro i
      cases i using Fin.addCases with
      | left i => simp [f,cylinderExpansion]
      | right j => simp [f,cylinderExpansion,-Fin.natAdd_eq_addNat]
  exact DFunLike.congr_fun eq p

/-- A section and a basis of the kernel provide simultaneous coordinates
for the projection and all of its fibres. -/
theorem surjection_fibreCoordinates (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) :
    let r := finrank k L.ker
    ∃ e : Vec k (r+m) ≃ₗ[k] Vec k n, ∀ z, L (e z) = z ∘ Fin.natAdd r := by
  intro r
  obtain ⟨J,split⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (y) : L (J y) = y := DFunLike.congr_fun split y
  let b := (finBasis k L.ker).equivFun
  let h : Vec k (r+m) →ₗ[k] Vec k r := LinearMap.funLeft k k (Fin.castAdd m)
  let t : Vec k (r+m) →ₗ[k] Vec k m := LinearMap.funLeft k k (Fin.natAdd r)
  let f := (L.ker.subtype.comp b.symm.toLinearMap).comp h + J.comp t
  have form (z) : f z = (b.symm (h z)).val + J (t z) := rfl
  have tail (z) : L (f z) = t z := by
    rw [form,map_add,show L (b.symm (h z)).val = 0 from (b.symm (h z)).property,zero_add,right]
  have bij : Function.Bijective f := by
    constructor
    · intro x y equal
      have last : t x = t y := (tail x).symm.trans ((congrArg L equal).trans (tail y))
      have first : h x = h y := by
        apply b.symm.injective
        apply Subtype.ext
        rw [form,form,last] at equal
        exact add_right_cancel equal
      funext i
      cases i using Fin.addCases with
      | left i => exact congrFun first i
      | right j => exact congrFun last j
    · intro x
      let v : L.ker := ⟨x - J (L x),by simp [LinearMap.mem_ker,right]⟩
      refine ⟨Fin.append (b v) (L x),?_⟩
      have first : h (Fin.append (b v) (L x)) = b v := funext fun i ↦ Fin.append_left ..
      have last : t (Fin.append (b v) (L x)) = L x := funext fun j ↦ Fin.append_right ..
      rw [form,first,last,b.symm_apply_apply]
      exact sub_add_cancel ..
  exact ⟨LinearEquiv.ofBijective f bij,tail⟩

/-- The coordinate ring of the full inverse image, in the original
coordinates, is a polynomial ring in exactly the kernel dimension. -/
theorem surjection_preimage_coordinateRing [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (S : Set (Vec k m)) :
    Nonempty ((Poly k n ⧸ vanishingIdeal k (L ⁻¹' S)) ≃+*
      Poly (Poly k m ⧸ vanishingIdeal k S) (finrank k L.ker)) := by
  let r := finrank k L.ker
  obtain ⟨e,coords⟩ := surjection_fibreCoordinates L onto
  let I := vanishingIdeal k S
  let q := Ideal.Quotient.mk I
  let split := cylinderExpansion k r m
  let P := split.toRingHom.comp (linearPullback e.toLinearMap).toRingHom
  let f := (MvPolynomial.map (σ := Fin r) q).comp P
  have sur : Function.Surjective (linearPullback e.toLinearMap) := by
    intro p
    refine ⟨linearPullback e.symm.toLinearMap p,MvPolynomial.funext fun x ↦ ?_⟩
    simp only [eval_linearPullback,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  have ontoF : Function.Surjective f := (MvPolynomial.map_surjective q (Ideal.Quotient.mk_surjective)).comp
    (split.surjective.comp sur)
  have point (p : Poly k n) (t : Vec k r) (y : Vec k m) :
      eval t (MvPolynomial.map (eval y) (P p)) = eval (e (Fin.append t y)) p :=
    (cylinderExpansion_eval _ _ _).trans (eval_linearPullback ..)
  have ker : vanishingIdeal k (L ⁻¹' S) = RingHom.ker f := by
    ext p
    change (∀ x ∈ L ⁻¹' S, aeval x p = 0) ↔ MvPolynomial.map q (P p) = 0
    constructor
    · intro van
      ext u
      simp only [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro y hy
      have zero : MvPolynomial.map (eval y) (P p) = 0 := MvPolynomial.funext fun t ↦ by
        rw [point,map_zero]
        apply van
        change L (e (Fin.append t y)) ∈ S
        simpa only [coords,Function.comp_def,Fin.append_right] using hy
      change eval y ((P p).coeff u) = 0
      rw [← coeff_map,zero]; rfl
    · intro zero x hx
      let z := e.symm x
      let t := z ∘ Fin.castAdd m
      let y := z ∘ Fin.natAdd r
      have evalPoint : e (Fin.append t y) = x := by
        have pair : Fin.append t y = z := by
          funext i
          cases i using Fin.addCases <;> simp [t,y,r,Function.comp_def,-Fin.natAdd_eq_addNat]
        rw [pair,e.apply_symm_apply]
      have hy : y ∈ S := by
        have eq : L x = y := (congrArg L (e.apply_symm_apply x)).symm.trans (coords z)
        exact eq ▸ hx
      have all : MvPolynomial.map (eval y) (P p) = 0 := by
        ext u
        simp only [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
        have v := congrArg (fun g ↦ g.coeff u) zero
        simp only [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at v
        exact (show (P p).coeff u ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp v) y hy
      change eval x p = 0
      rw [← evalPoint,← point,all,map_zero]
  rw [ker]
  exact ⟨RingHom.quotientKerEquivOfSurjective ontoF⟩

theorem affineDim_surjection_preimage [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (S : Set (Vec k m)) :
    affineDim (L ⁻¹' S) = affineDim S + finrank k L.ker := by
  obtain ⟨e⟩ := surjection_preimage_coordinateRing L onto S
  simpa only [affineDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin]
    using ringKrullDim_eq_of_ringEquiv e

theorem prime_surjection_preimage [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) {S : Set (Vec k m)} (prime : (vanishingIdeal k S).IsPrime) :
    (vanishingIdeal k (L ⁻¹' S)).IsPrime := by
  obtain ⟨e⟩ := surjection_preimage_coordinateRing L onto S
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (Function.Injective.isDomain e.toRingHom e.injective)

end DimensionGrowth
