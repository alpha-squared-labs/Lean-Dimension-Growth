/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffinePointCount
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.Away.Basic

/-! Point counts of birational affine parameter models differ by the
number of points on their lower-dimensional boundaries. -/
public noncomputable section
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

private def awayFieldPoints (g : A) (L : Type) [Field L] [Algebra k L] :
    (Localization.Away g →ₐ[k] L) ≃ {v : A →ₐ[k] L // v g ≠ 0} where
  toFun v := ⟨v.comp (IsScalarTower.toAlgHom k A (Localization.Away g)),
    ((IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away g) g).map v).ne_zero⟩
  invFun v := IsLocalization.Away.liftAlgHom g (f:=v.val) v.property.isUnit
  right_inv v := Subtype.ext (AlgHom.ext fun x ↦ IsLocalization.Away.lift_eq (S:=Localization.Away g) (g:=v.val.toRingHom) g v.property.isUnit x)
  left_inv v := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    apply RingHom.ext
    intro x
    let w := v.comp (IsScalarTower.toAlgHom k A (Localization.Away g))
    have unit : IsUnit (w g) := (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away g) g).map v
    exact IsLocalization.Away.lift_eq (S:=Localization.Away g) (g:=w.toRingHom) g unit x

private def quotientFieldPoints (g : A) (L : Type) [Field L] [Algebra k L] :
    ((A ⧸ Ideal.span {g}) →ₐ[k] L) ≃ {v : A →ₐ[k] L // v g = 0} where
  toFun v := ⟨v.comp (Ideal.Quotient.mkₐ k _), by
    change v (Ideal.Quotient.mk _ g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g),map_zero]⟩
  invFun v := Ideal.Quotient.liftₐ _ v.val ((RingHom.ker v.val.toRingHom).span_singleton_le_iff_mem.mpr v.property)
  right_inv v := rfl
  left_inv v := AlgHom.ext fun x ↦ by obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- A nonzero cut in a finite type affine domain of dimension at most d+1
changes the field-valued point count by at most C*(#L)^d, in every finite
extension L of the ground field. -/
theorem affineParameter_principalBoundary [IsDomain A] [Algebra.FiniteType k A]
    (g : A) (nz : g ≠ 0) (d : ℕ) (dim : ringKrullDim A ≤ (d+1:ℕ)) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Fintype L] [Algebra k L],
      ∃ t ≤ C*(Fintype.card L)^d, Nat.card (Localization.Away g →ₐ[k] L) + t = Nat.card (A →ₐ[k] L) := by
  classical
  let Q := A ⧸ Ideal.span {g}
  have drop := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero nz)).trans dim
  have qdim : ringKrullDim Q ≤ d := by
    cases e : ringKrullDim Q with
    | bot => exact bot_le
    | coe x =>
      change ringKrullDim Q + 1 ≤ _ at drop
      rw [e] at drop
      cases x with
      | top =>
        have imp : (⊤:ℕ∞)+1 ≤ (d+1:ℕ) := WithBot.coe_le_coe.mp drop
        simp at imp
      | coe n =>
        have small : ((n+1:ℕ):ℕ∞) ≤ (d+1:ℕ) := WithBot.coe_le_coe.mp drop
        have le : n+1 ≤ d+1 := by exact_mod_cast small
        exact WithBot.coe_le_coe.mpr (show (n:ℕ∞) ≤ (d:ℕ) by exact_mod_cast (Nat.le_of_succ_le_succ le))
  obtain ⟨C,bound⟩ := Deligne.affine_pointCount_of_dimension (K:=k) (A:=Q) d qdim
  obtain ⟨_,fin⟩ := Deligne.affine_pointCount_of_dimension (K:=k) (A:=A) (d+1) dim
  refine ⟨C,fun L _ _ _ ↦ ?_⟩
  have : Finite (A →ₐ[k] L) := (fin L).1
  let z := quotientFieldPoints (k:=k) g L
  let u := awayFieldPoints (k:=k) g L
  have : Finite (Q →ₐ[k] L) := (bound L).1
  have : Finite (Localization.Away g →ₐ[k] L) := Finite.of_injective _ u.injective
  refine ⟨Nat.card (Q →ₐ[k] L),(bound L).2,?_⟩
  rw [Nat.add_comm,←Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCongr z u).trans (Equiv.sumCompl _))

/-- A common principal open gives a codimension-one bound for the
difference of the point counts of the two arithmetic affine models. -/
theorem affineParameter_birationalCount [IsDomain A] [Algebra.FiniteType k A]
    {B : Type} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (g : A) (h : B) (ng : g ≠ 0) (nh : h ≠ 0) (d : ℕ)
    (dimA : ringKrullDim A ≤ (d+1:ℕ)) (dimB : ringKrullDim B ≤ (d+1:ℕ))
    (e : Localization.Away g ≃ₐ[k] Localization.Away h) :
    ∃ C ≥ (0:ℝ), ∀ (L : Type) [Field L] [Fintype L] [Algebra k L],
      ‖(Nat.card (A →ₐ[k] L) : ℂ) - (Nat.card (B →ₐ[k] L) : ℂ)‖ ≤ C*(Fintype.card L:ℝ)^d := by
  obtain ⟨C,a⟩ := affineParameter_principalBoundary (k:=k) g ng d dimA
  obtain ⟨D,b⟩ := affineParameter_principalBoundary (k:=k) h nh d dimB
  refine ⟨(C:ℝ)+D,by positivity,fun L _ _ _ ↦ ?_⟩
  obtain ⟨s,hs,ac⟩ := a L
  obtain ⟨t,ht,bc⟩ := b L
  have same := Nat.card_congr (AlgEquiv.arrowCongr e (AlgEquiv.refl : L ≃ₐ[k] L))
  rw [←ac,←bc,same,Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub]
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add (by rw [Complex.norm_natCast]; exact_mod_cast hs)
    (by rw [Complex.norm_natCast]; exact_mod_cast ht))

end DimensionGrowth
