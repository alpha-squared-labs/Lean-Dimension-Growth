/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeHigherArrow
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTwoPowerConstantVanishing
public import Mathlib.GroupTheory.Index

/-! A cardinal estimate in a single degree extends from one binary
coefficient to all powers of two. No compatibility or chosen bases for
the Tate classes in distinct precisions is required. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

private theorem exactCard (S : ShortComplex Ab) (ex : S.Exact) [Finite S.X₁] [Finite S.X₃] :
    Finite S.X₂ ∧ Nat.card S.X₂ ≤ Nat.card S.X₁ * Nat.card S.X₃ := by
  have eq : S.g.hom.ker = S.f.hom.range :=
    le_antisymm (S.ab_exact_iff_ker_le_range.mp ex) (by
      rintro _ ⟨x,rfl⟩
      exact ConcreteCategory.congr_hom S.zero x)
  have : Finite S.f.hom.range := Finite.of_surjective _ S.f.hom.rangeRestrict_surjective
  have : Finite S.g.hom.ker := eq ▸ inferInstanceAs (Finite S.f.hom.range)
  have : Finite S.g.hom.range := inferInstance
  refine ⟨S.g.hom.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩,?_⟩
  rw [← AddSubgroup.card_ker_mul_card_range S.g.hom,eq]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective _ S.f.hom.rangeRestrict_surjective)
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

variable (F : Ab ⥤ Ab) [F.Additive]
    (exact : ∀ (S : ShortComplex Ab), S.ShortExact → (S.map F).Exact)
    (b : ℕ)
local notation "Z" n:arg => AddCommGrpCat.of (ZMod (2 ^ n))
include exact in

/-- If an additive functor takes short exact sequences to sequences exact
in the middle, a binary bound of b elements gives b^n at precision n. -/
theorem binaryDevissage_card (base : Finite (F.obj (Z 1)) ∧ Nat.card (F.obj (Z 1)) ≤ b) (n : ℕ) :
    Finite (F.obj (Z n)) ∧ Nat.card (F.obj (Z n)) ≤ b ^ n := by
  induction n with
  | zero =>
    have zero : IsZero (Z 0) := AddCommGrpCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton (ZMod 1))
    have z := F.map_isZero zero
    have : Subsingleton (F.obj (Z 0)) := AddCommGrpCat.isZero_iff_subsingleton.mp z
    exact ⟨inferInstance,by rw [pow_zero]; exact Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩
  | succ n ih =>
    let d := pow_dvd_pow 2 n.le_succ
    let π := (ZMod.castHom d (ZMod (2^n))).toAddMonoidHom
    have onto : Function.Surjective π := ZMod.castHom_surjective d
    have card : Nat.card π.ker = 2 := by
      have e := AddSubgroup.card_ker_mul_card_of_surjective onto
      rw [Nat.card_zmod,Nat.card_zmod] at e
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) n) (e.trans (pow_succ' 2 n))
    let e := (ZMod.ringEquivCongr (show 2^1 = Nat.card π.ker by simpa using card.symm)).toAddEquiv.trans
      (zmodAddCyclicAddEquiv inferInstance)
    let S := ShortComplex.mk (AddCommGrpCat.ofHom π.ker.subtype) (AddCommGrpCat.ofHom π)
      (by ext x; exact x.property)
    have seq : S.ShortExact := {
      mono_f := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr onto
      exact := S.ab_exact_iff_ker_le_range.mpr (fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩) }
    let iso : (Z 1) ≅ S.X₁ := e.toAddCommGrpIso
    let v := (F.mapIso iso).addCommGroupIsoToAddEquiv
    have : Finite (F.obj (Z 1)) := base.1
    have : Finite (F.obj S.X₁) := Finite.of_equiv _ v.toEquiv
    have : Finite (F.obj S.X₃) := ih.1
    have : Finite (S.map F).X₁ := inferInstanceAs (Finite (F.obj S.X₁))
    have : Finite (S.map F).X₃ := inferInstanceAs (Finite (F.obj S.X₃))
    have bound := exactCard (S.map F) (exact S seq)
    refine ⟨bound.1,bound.2.trans ?_⟩
    change Nat.card (F.obj S.X₁) * Nat.card (F.obj (Z n)) ≤ b ^ (n+1)
    rw [← Nat.card_congr v.toEquiv,pow_succ' b n]
    exact Nat.mul_le_mul base.2 ih.2

end DimensionGrowth.EndpointOrthogonality
