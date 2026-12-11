/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveCompactSupportFirstCount
import StacksFrontier.CategoryTheory.Sites.UniverseLiftCohomology
import Mathlib.GroupTheory.Index

/-! First compactly supported cohomology of the actual smooth compactification
of a finite cover, including positive genus and any finite boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Curves Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleSiteComparison Module
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {X U : Scheme.{0}}
    (q : X ⟶ Spec (.of K)) [IsCurve K q] [Smooth q] [IsProper q]
    (j : U ⟶ X) [IsOpenImmersion j]
local notation "Λ" => ZMod 2
local notation "M" => ModuleCat.of Λ Λ
local notation "L" => compactConstantLocalization j M
local notation "B" => {x : X // x ∉ Set.range j}
local notation "r" => Nat.card (B)

include q in
theorem properBinaryFirst_card_genus :
    Nat.card (Sheaf.H.{0} (constantModTwoAbelian X) 1) = 2 ^ (2 * genus q) := by
  let e := smallEtaleClassLift (constantModTwoAbelian X) 1
  let iso : (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj (constantModTwoAbelian X) ≅
      etaleConstantSheaf.{0,0} X Λ := Stacks.Sheaves.UniverseLift.uliftSheafFunctorConstantSheafIso.{1,0}
    X.smallEtaleTopology (AddCommGrpCat.of Λ)
  let cmp : Sheaf.H.{0} (constantModTwoAbelian X) 1 ≃+ Sheaf.H.{1} (etaleConstantSheaf.{0,0} X Λ) 1 :=
    e.trans (((Sheaf.functorH.{1} _ 1).mapIso iso).addCommGroupIsoToAddEquiv)
  rw [Nat.card_congr cmp.toEquiv]
  exact natCard_sheafH_one_etaleConstantSheaf_zmod_of_isProper q (m := 2) (isUnit_iff_ne_zero.mpr (NeZero.ne _))

include q in
theorem compactBinaryFirst_card_genus [Finite (B)] :
    Nat.card (compactCohomology j (constantModTwoModule U) 1) = 2 ^ (2 * genus q + (r - 1)) := by
  classical
  let seq := compactConstantLocalization_shortExact j M
  let f := Sheaf.H.map.{0} (L).f 1
  let δ := Sheaf.H.δ.{0} seq 0 1 rfl
  let g := Sheaf.H.map.{0} (L).g 0
  let e := compactBoundaryCoordinates j q (Equiv.refl (B))
  have one := (finiteBoundary_zeroOne j q).2
  have sur : Function.Surjective f := fun x ↦ Sheaf.H.longSequence_exact₂ seq x (one.elim _ 0)
  have ker : f.ker = δ.range := AddSubgroup.ext fun x ↦
    (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁'.{0} seq 0 1 rfl) x
  have dker : δ.ker = g.range := AddSubgroup.ext fun x ↦
    (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃'.{0} seq 0 1 rfl) x
  have size : Nat.card (Sheaf.H.{0} (L).X₃ 0) = 2 ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod]
  have product := AddSubgroup.card_ker_mul_card_range δ
  rw [dker,size] at product
  have factor : Nat.card δ.range = 2 ^ (r - 1) := by
    cases isEmpty_or_nonempty (B) with
    | inl empty =>
      rw [Nat.card_of_isEmpty (α := (B)), pow_zero] at product
      rw [Nat.card_of_isEmpty (α := (B)), Nat.zero_sub, pow_zero]
      exact Nat.dvd_one.mp ⟨_, (mul_comm _ _).trans product |>.symm⟩
    | inr point =>
      let diag := g.comp (binaryGlobalConstant X)
      have inj : Function.Injective diag := by
        intro a b eq
        have eval (v : Λ) : e (diag v) point.some = v :=
          compactBoundaryCoordinates_constant j q (Equiv.refl (B)) v point.some
        exact (eval a).symm.trans ((congrArg (fun w ↦ e w point.some) eq).trans (eval b))
      have onto : g.range = diag.range := by
        ext x
        constructor
        · rintro ⟨z,rfl⟩
          obtain ⟨v,rfl⟩ := binaryGlobalConstant_surjective X z
          exact ⟨v,rfl⟩
        · rintro ⟨v,rfl⟩
          exact ⟨_,rfl⟩
      have cardinal := Nat.card_congr (Equiv.ofBijective diag.rangeRestrict
        ⟨fun _ _ h ↦ inj (congrArg Subtype.val h),diag.rangeRestrict_surjective⟩)
      rw [Nat.card_zmod] at cardinal
      rw [onto,←cardinal] at product
      have pos : 0 < r := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [product,← pow_succ',show r - 1 + 1 = r by omega]
  have result := (AddSubgroup.card_ker_mul_card_of_surjective sur).symm
  change Nat.card (compactCohomology j (constantModTwoModule U) 1) = _ at result
  have proper : Nat.card (Sheaf.H.{0} (L).X₂ 1) = 2 ^ (2 * genus q) := properBinaryFirst_card_genus q
  rw [ker,factor,proper,mul_comm,←pow_add] at result
  exact result

end DimensionGrowth.Fourier
