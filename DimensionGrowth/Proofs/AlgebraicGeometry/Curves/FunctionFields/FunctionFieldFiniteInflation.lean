/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The two short exactness lemmas below are adapted from Tau Ceti,
GroupCohomology/LowDegree, commit 76161b5b, Apache 2.0.
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! Inflation over an acyclic finite normal subgroup preserves vanishing
in each positive degree. Dimension shifting uses an injective ambient
representation and the usual inflation–restriction sequence in degree one. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits groupCohomology Rep
namespace DimensionGrowth.FunctionFieldTsen
variable {k G : Type} [CommRing k] [Group G]

variable (k G) in
/-- Taking invariants preserves a short exact sequence of `G`-representations when the first
cohomology of its kernel vanishes. -/
private theorem shortExact_map_invariantsFunctor {X : ShortComplex (Rep.{0} k G)}
    (hX : X.ShortExact) (h1 : IsZero (groupCohomology X.X₁ 1)) :
    (X.map (invariantsFunctor k G)).ShortExact := by
  have h0 : (X.map (cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ 0)).ShortExact := by
    refine { exact := mapShortComplex₂_exact hX 0, mono_f := ?_, epi_g := ?_ }
    · -- The first map of `X.map (cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor _ _ 0)` unfolds to the degree-zero
      -- cohomology map; rewriting `functor_map` alone does not unfold the
      -- mapped short complex's `f` projection.
      change Mono (map (MonoidHom.id G) X.f 0)
      exact @mono_map_0_of_mono _ _ _ _ _ _ X.f hX.mono_f
    · exact (mapShortComplex₃_exact hX (i := 0) (j := 1) rfl).epi_f
        (h1.eq_of_tgt _ _)
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (H0Iso X.X₁) (H0Iso X.X₂) (H0Iso X.X₃)
      (by exact (map_id_comp_H0Iso_hom X.f).symm)
      (by exact (map_id_comp_H0Iso_hom X.g).symm)) h0

variable (S : Subgroup G) [S.Normal]

local instance : (quotientToInvariantsFunctor.{0,0,0} k S).Additive where

/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `H¹(S, X₁) = 0`, then taking `S`-invariants
preserves short exactness as a sequence of representations of `G ⧸ S`. -/
private theorem shortExact_map_quotientToInvariantsFunctor {X : ShortComplex (Rep.{0} k G)}
    (hX : X.ShortExact) (h1 : IsZero (groupCohomology (res S.subtype X.X₁) 1)) :
    (X.map (quotientToInvariantsFunctor k S)).ShortExact := by
  have hXS : (X.map (resFunctor S.subtype)).ShortExact :=
    (Rep.shortExact_res S.subtype).2 hX
  have h := shortExact_map_invariantsFunctor k S hXS h1
  exact (CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k (G ⧸ S)) (ModuleCat k))) (by
      -- After forgetting the quotient action, the object and maps of
      -- `quotientToInvariantsFunctor` unfold to invariants of the restriction;
      -- rewriting functor composition alone does not identify these fields.
      change ((X.map (resFunctor S.subtype)).map (invariantsFunctor k S)).ShortExact
      exact h)


private theorem quotient_injective (I : Rep.{0} k G) [Injective I] :
    Injective (I.quotientToInvariants S) where
  factors {X Y} g f _ := by
    let F := resFunctor (k:=k) (QuotientGroup.mk' S)
    let u : F.obj X ⟶ I := F.map g ≫ ofHom (I.ρ.quotientToInvariants_lift S)
    have : Mono (F.map f) := (Rep.mono_iff_injective _).mpr ((Rep.mono_iff_injective f).mp inferInstance)
    let h := Injective.factorThru u (F.map f)
    have hfix (y : Y) : h.hom y ∈ Representation.invariants (I.ρ.comp S.subtype) := by
      intro s
      have z := Rep.hom_comm_apply h (s : G) y
      change h.hom (Y.ρ (QuotientGroup.mk' S s) y) = I.ρ s (h.hom y) at z
      simpa [(QuotientGroup.eq_one_iff _).mpr s.property] using z.symm
    let h' : Y ⟶ I.quotientToInvariants S := ofHom
      ⟨h.hom.toLinearMap.codRestrict _ hfix, fun a ↦ QuotientGroup.induction_on a fun t ↦
        LinearMap.ext fun y ↦ Subtype.ext (Rep.hom_comm_apply h t y)⟩
    refine ⟨h', Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))⟩
    apply Subtype.ext
    exact congrArg (fun e : F.obj X ⟶ I ↦ e.hom x) (Injective.comp_factorThru u (F.map f))

private theorem positive_injective (I : Rep.{0} k G) [Injective I] (n : ℕ) :
    IsZero (groupCohomology I (n+1)) := by
  refine (groupCohomologyIsoExt I (n+1)).isZero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mpr ?_)
  exact Abelian.Ext.subsingleton_of_injective _ _ n

private def shiftVanishing {X : ShortComplex (Rep.{0} k G)} (hX : X.ShortExact)
    (n : ℕ) (v : ∀ j : ℕ, IsZero (groupCohomology X.X₂ (j+1))) :
    groupCohomology X.X₃ (n+1) ≅ groupCohomology X.X₁ (n+2) :=
  (map_cochainsFunctor_shortExact hX).δIso (n+1) (n+2) rfl (v n) (v (n+1))

/-- Vanishing of ordinary group cohomology can be tested on the quotient
acting on invariants if the normal subgroup is acyclic in positive degrees. -/
theorem finite_normal_acyclic_iff [Finite G] (A : Rep.{0} k G)
    (v : ∀ j : ℕ, IsZero (groupCohomology (res S.subtype A) (j+1))) (n : ℕ) :
    IsZero (groupCohomology A (n+1)) ↔ IsZero (groupCohomology (A.quotientToInvariants S) (n+1)) := by
  classical
  induction n generalizing A with
  | zero =>
    have : Epi (H1InfRes A S).f := (H1InfRes_exact A S).epi_f ((v 0).eq_of_tgt _ _)
    have : IsIso (H1InfRes A S).f := isIso_of_mono_of_epi _
    exact (asIso (H1InfRes A S).f).isZero_iff.symm
  | succ n ih =>
    let : EnoughInjectives (Rep k G) :=
      equivalenceModuleMonoidAlgebra.enoughInjectives_iff.2 (ModuleCat.enoughInjectives _)
    let X := ShortComplex.cokernelSequence (Injective.ι A)
    have ex : X.ShortExact := TauCeti.cokernelSequence_shortExact _
    have rex := (shortExact_res S.subtype).mpr ex
    have qex := shortExact_map_quotientToInvariantsFunctor S ex (v 0)
    have rI : Injective (res S.subtype X.X₂) :=
      (coindResAdjunction.{0,0,0} k S).map_injective _ (inferInstanceAs (Injective (Injective.under A)))
    have qI : Injective (X.X₂.quotientToInvariants S) :=
      @quotient_injective _ _ _ _ S _ X.X₂ (inferInstanceAs (Injective (Injective.under A)))
    have cv (j : ℕ) : IsZero (groupCohomology (res S.subtype X.X₃) (j+1)) :=
      (shiftVanishing rex j (positive_injective (res S.subtype X.X₂))).isZero_iff.mpr (v (j+1))
    exact (shiftVanishing ex n (positive_injective (Injective.under A))).isZero_iff.symm.trans
      ((ih X.X₃ cv).trans (shiftVanishing qex n (positive_injective (X.X₂.quotientToInvariants S))).isZero_iff)

end DimensionGrowth.FunctionFieldTsen
