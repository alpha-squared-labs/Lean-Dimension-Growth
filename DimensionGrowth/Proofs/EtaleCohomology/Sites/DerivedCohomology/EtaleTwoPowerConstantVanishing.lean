/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyFixedScalars
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import TauCeti.CategoryTheory.Sites.Limits
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! In any fixed degree on the small étale site, vanishing for constant
coefficients modulo two implies vanishing at every binary precision. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth

/-- The ordinary reduction on the cyclic additive groups at successive precisions. -/
def primePowerReduction (p n : ℕ) : AddCommGrpCat.of (ZMod (p^(n+1))) ⟶ AddCommGrpCat.of (ZMod (p^n)) :=
  AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p^n))).toAddMonoidHom

/-- In a reduction from p^(n+1) to p^n the kernel is cyclic of order p. -/
theorem primePowerReduction_shortExact (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ (f : AddCommGrpCat.of (ZMod p) ⟶ AddCommGrpCat.of (ZMod (p^(n+1))))
      (w : f ≫ primePowerReduction p n = 0), (ShortComplex.mk f (primePowerReduction p n) w).ShortExact := by
  let d := pow_dvd_pow p n.le_succ
  let π := (ZMod.castHom d (ZMod (p^n))).toAddMonoidHom
  have onto : Function.Surjective π := ZMod.castHom_surjective d
  have card : Nat.card π.ker = p := by
    have e := AddSubgroup.card_ker_mul_card_of_surjective onto
    rw [Nat.card_zmod, Nat.card_zmod] at e
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) (e.trans (pow_succ' p n))
  let basis : ZMod p ≃+ π.ker :=
    (ZMod.ringEquivCongr (show p = Nat.card π.ker from card.symm)).toAddEquiv.trans
      (zmodAddCyclicAddEquiv inferInstance)
  let f := AddCommGrpCat.ofHom (π.ker.subtype.comp basis.toAddMonoidHom)
  have w : f ≫ primePowerReduction p n = 0 := by ext x; exact (basis x).property
  let S := ShortComplex.mk f (primePowerReduction p n) w
  refine ⟨f, w, ?_⟩
  refine {
    mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (Subtype.val_injective.comp basis.injective)
    epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr onto
    exact := S.ab_exact_iff_ker_le_range.mpr ?_ }
  intro x hx
  refine ⟨basis.symm ⟨x,hx⟩, ?_⟩
  exact congrArg Subtype.val (basis.apply_symm_apply ⟨x,hx⟩)

/-- Finiteness of the constant mod-p cohomology in one specified degree on a
scheme gives finiteness in that same degree at every positive p-power precision. -/
theorem finite_constantPrimePowerCohomology (X : Scheme.{0}) (i p : ℕ) [Fact p.Prime]
    (prime : Finite (Sheaf.H.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ZMod p))) i)) (n : ℕ) :
    Finite (Sheaf.H.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ZMod (p^(n+1))))) i) := by
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}
  induction n with
  | zero =>
    let e : AddCommGrpCat.of (ZMod (p^(0+1))) ≅ AddCommGrpCat.of (ZMod p) :=
      (ZMod.ringEquivCongr (show p^(0+1) = p from pow_one p)).toAddEquiv.toAddCommGrpIso
    have : Finite ((C ⋙ Sheaf.functorH.{0} _ i).obj (AddCommGrpCat.of (ZMod p))) := prime
    exact Finite.of_equiv _ (((C ⋙ Sheaf.functorH.{0} _ i).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.symm)
  | succ n ih =>
    obtain ⟨f,w,hs⟩ := primePowerReduction_shortExact p (n+1)
    let F := Sheaf.H.map (C.map f) i
    let G := Sheaf.H.map (C.map (primePowerReduction p (n+1))) i
    let := Fintype.ofFinite (Sheaf.H.{0} (C.obj (AddCommGrpCat.of (ZMod p))) i)
    let := Fintype.ofFinite (Sheaf.H.{0} (C.obj (AddCommGrpCat.of (ZMod (p^(n+1))))) i)
    let := AddGroup.fintypeOfKerLeRange F G
      (fun y hy ↦ Sheaf.H.longSequence_exact₂ (hs.map_of_exact C) y hy)
    infer_instance

abbrev ordinaryTwoPowerCohomology (X : Scheme.{0}) (n i : ℕ) :=
  Sheaf.H.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ZMod (2 ^ n)))) i

/-- Reduction from precision n+1 to n has a cyclic order-two kernel.
Exactness of sheaf cohomology in the middle degree then propagates vanishing. -/
theorem ordinaryTwoPowerCohomology_of_modTwo (X : Scheme.{0}) (i : ℕ)
    (binary : Subsingleton (ordinaryTwoPowerCohomology X 1 i)) (n : ℕ) :
    Subsingleton (ordinaryTwoPowerCohomology X n i) := by
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}
  let H := Sheaf.functorH.{0} X.smallEtaleTopology i
  induction n with
  | zero =>
    have z : IsZero (AddCommGrpCat.of (ZMod 1)) := AddCommGrpCat.isZero_iff_subsingleton.mpr inferInstance
    exact AddCommGrpCat.isZero_iff_subsingleton.mp (H.map_isZero (C.map_isZero z))
  | succ n ih =>
    obtain ⟨f,w,seq⟩ := primePowerReduction_shortExact 2 n
    have left : Subsingleton (Sheaf.H.{0} (C.obj (AddCommGrpCat.of (ZMod 2))) i) := by
      let e : AddCommGrpCat.of (ZMod (2^1)) ≅ AddCommGrpCat.of (ZMod 2) :=
        (ZMod.ringEquivCongr (pow_one (2:ℕ))).toAddEquiv.toAddCommGrpIso
      have : Subsingleton ((C ⋙ H).obj (AddCommGrpCat.of (ZMod (2^1)))) := binary
      exact ((C ⋙ H).mapIso e).addCommGroupIsoToAddEquiv.symm.injective.subsingleton
    apply subsingleton_of_forall_eq 0
    intro y
    obtain ⟨x,hx⟩ := Sheaf.H.longSequence_exact₂ (seq.map_of_exact C) y
      (ih.elim _ 0)
    exact hx.symm.trans ((congrArg (Sheaf.H.map (C.map f) i) (left.elim x 0)).trans (map_zero _))

end DimensionGrowth
