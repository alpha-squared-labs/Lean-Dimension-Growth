/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueChart

/-! Rational points on the localization of an ideal quotient, with the
values of every polynomial coordinate tracked under the bijection. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ} (I : Ideal (Poly F n)) (g : Poly F n)
local notation "A" => Poly F n ⧸ I
local notation "B" => Localization.Away (Ideal.Quotient.mk I g)
local notation "r" => principalPolynomialClass I g
local notation "Y" => {x : Vec L n // (∀ f ∈ I, aeval x f = 0) ∧ aeval x g ≠ 0}

private def principalCoordinates (a : (B) →ₐ[F] L) : Vec L n := fun i ↦ a ((r) (X i))

private theorem principalCoordinates_eval (a : (B) →ₐ[F] L) (f : Poly F n) :
    a ((r) f) = aeval (principalCoordinates I g a) f := by
  let b := (IsScalarTower.toAlgHom F (A) (B)).comp (Ideal.Quotient.mkₐ F I)
  exact DFunLike.congr_fun (aeval_unique (a.comp b)) f

/-- Bijection over any extension of the coefficient field, without choosing
generators of the ideal or changing the ambient number of variables. -/
@[no_expose] def principalPolynomialPointsEquiv : ((B) →ₐ[F] L) ≃ (Y) := by
  let x (a : (B) →ₐ[F] L) := principalCoordinates I g a
  have pt (a : (B) →ₐ[F] L) : (∀ f ∈ I, aeval (x a) f = 0) ∧ aeval (x a) g ≠ 0 := by
    constructor
    · intro f hf
      rw [← principalCoordinates_eval]
      change a (algebraMap (A) (B) (Ideal.Quotient.mk I f)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero,map_zero]
    · rw [← principalCoordinates_eval]
      exact (((IsLocalization.Away.algebraMap_isUnit (S := B) (Ideal.Quotient.mk I g))).map a).ne_zero
  apply Equiv.ofBijective (fun a ↦ (⟨x a,pt a⟩ : Y))
  constructor
  · intro a b hab
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I g))
    apply RingHom.ext
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (principalCoordinates_eval I g a f).trans
      ((congrArg (fun z : Vec L n ↦ aeval z f) (congrArg Subtype.val hab)).trans (principalCoordinates_eval I g b f).symm)
  · intro z
    let q := Ideal.Quotient.liftₐ I (aeval (R := F) z.val) z.property.1
    let b := IsLocalization.Away.liftAlgHom (S := B) (Ideal.Quotient.mk I g) (f := q) z.property.2.isUnit
    refine ⟨b,Subtype.ext (funext fun i ↦ ?_)⟩
    change b ((r) (X i)) = z.val i
    change IsLocalization.Away.lift (g := q.toRingHom) (Ideal.Quotient.mk I g) z.property.2.isUnit (algebraMap (A) (B) (Ideal.Quotient.mk I (X i))) = _
    exact (IsLocalization.Away.lift_eq ..).trans (aeval_X ..)

theorem principalPolynomialPointsEquiv_eval (a : (B) →ₐ[F] L) (f : Poly F n) :
    a ((r) f) = aeval ((principalPolynomialPointsEquiv I g a).val) f := principalCoordinates_eval I g a f

end DimensionGrowth.Deligne
