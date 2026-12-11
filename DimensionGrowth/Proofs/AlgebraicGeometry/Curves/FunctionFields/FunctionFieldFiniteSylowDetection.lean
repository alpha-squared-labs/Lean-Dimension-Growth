/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The trace computation is adapted from the Tau Ceti contributors,
RepresentationTheory/FiniteIndex, commit 76161b5b, Apache 2.0.
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.GroupTheory.Sylow

/-! Detection of ordinary group cohomology by Sylow subgroups. Only the
finite-index unit and trace, Shapiro, and their composite are needed. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Rep groupCohomology
namespace DimensionGrowth.FunctionFieldTsen
variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

open Classical in
private theorem transfer_index
    (A : Rep k G) :
    (resCoindAdjunction k S.subtype).unit.app A ≫ (coindResAdjunction.{0,0,0} k S).counit.app A =
      S.index • 𝟙 A := by
  rw [← Nat.cast_smul_eq_nsmul k]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, coindResAdjunction_counit_app,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have h : (Hom.hom (indCoindIso (res S.subtype A)).inv)
      ((Hom.hom ((resCoindAdjunction k S.subtype).unit.app A)) a) =
      coindToInd (res S.subtype A) ((Hom.hom ((resCoindAdjunction k S.subtype).unit.app A)) a) :=
    LinearMap.congr_fun (indCoindIso_inv_hom_toLinearMap (res S.subtype A)) _
  -- The trace evaluated on a class `⟦g ⊗ b⟧` is `g⁻¹ • b`; the unit evaluated at `g` is `g • a`.
  have hcounit (g : G) (b : A) : ((indResAdjunction k S.subtype).counit.app A).hom
      (Representation.IndV.mk S.subtype (res S.subtype A).ρ g b) = A.ρ g⁻¹ b := by
    simp [indResAdjunction, indResHomEquiv]
  have hunit (g : G) : (((resCoindAdjunction k S.subtype).unit.app A).hom a).val g = A.ρ g a := rfl
  rw [h, coindToInd_apply, map_sum]
  refine (Finset.sum_congr rfl (g := fun _ => a) fun q _ => ?_).trans ?_
  · induction q using Quotient.inductionOn with
    | h g =>
      rw [Quotient.liftOn_mk, hcounit, hunit, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self]
  · rw [Finset.sum_const, Finset.card_univ, QuotientGroup.card_quotient_rightRel, Rep.smul_hom,
      Representation.IntertwiningMap.smul_apply, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
    -- `a` lives in `(𝟭 _).obj A`, so `Rep.hom_id` does not match syntactically; the identity
    -- morphism acts as the identity by definition.
    rfl


/-- If the restricted cohomology vanishes, the subgroup index annihilates
each ordinary cohomology class. -/
theorem finite_index_annihilates (A : Rep k G) (n : ℕ)
    (zero : IsZero (groupCohomology (res S.subtype A) n)) (x : groupCohomology A n) :
    S.index • x=0 := by
  classical
  let H := cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ n
  let u := (resCoindAdjunction k S.subtype).unit.app A
  let t := (coindResAdjunction.{0,0,0} k S).counit.app A
  have z : IsZero (H.obj (coind S.subtype (res S.subtype A))) :=
    (coindIso (res S.subtype A) n).isZero_iff.mpr zero
  have eq' : H.map (u ≫ t) = 0 := by rw [H.map_comp,z.eq_of_tgt (H.map u) 0,zero_comp]
  have eq0 : H.map (S.index • 𝟙 A) = 0 :=
    (congrArg (fun f : A ⟶ A ↦ H.map f) (transfer_index S A)).symm.trans eq'
  rw [H.map_nsmul,H.map_id] at eq0
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eq0) x

/-- Joint detection by all Sylow subgroups. -/
theorem finite_sylow_detect {G : Type} [Group G] [Finite G] (A : Rep k G) (n : ℕ)
    (zero : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsZero (groupCohomology (res P.toSubgroup.subtype A) n)) :
    IsZero (groupCohomology A n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro x
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  by_contra h
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd h
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice inferInstance
  exact P.not_dvd_index (dvd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (finite_index_annihilates P.toSubgroup A n (zero p P) x)))

end DimensionGrowth.FunctionFieldTsen
