/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCompactificationTransport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCoverScalarExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSchemeIsoTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyFieldExtension

/-! The Frobenius power law for the compact cohomology of the pullback
of the coefficient functions on the simultaneous Artin–Schreier and Kummer cover.
The comparison commutes with all deck translations before taking a character space. -/
@[expose] public noncomputable section
open Stacks.Frobenius AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 750000

private theorem intertwines_inverse {C : Type*} [Category* C] {X Y : C} (u : X ≅ Y)
    {x : X ⟶ X} {y : Y ⟶ Y} (h : x ≫ u.hom = u.hom ≫ y) :
    y ≫ u.inv = u.inv ≫ x := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

section Sheaf
variable (Λ : Type) [CommRing Λ] {F : Type} [Field F] [Fintype F] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f))
    (E : Type) [Field E] [Fintype E] [Algebra F E] (Ω : Type) [Field Ω]
    [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω] (i : ℤ)
    (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (q : Fintype.card F = p ^ a)
    (m : ℕ) (q' : Fintype.card E = p ^ (a * (m + 1)))
local notation "f'" => pullback.snd f (specAlgebraMap F E)
local notation "J'" => compactificationFieldBaseChange f J E
local notation "P" => etaleModuleInverseImage.{0,0} Λ (pullback.fst f (specAlgebraMap F E))
local notation "C" => compactSupportFrobeniusFunctor.{0,0} Λ f J Ω
local notation "C'" => compactSupportFrobeniusFunctor.{0,0} Λ (f') (J') Ω
local notation "φ" => canonicalCompactSupportFrobeniusNatTrans.{0,0} Λ f J Ω p a q
local notation "φ'" => canonicalCompactSupportFrobeniusNatTrans.{0,0} Λ (f') (J') Ω p (a*(m+1)) q'
local notation "cmp" => compactSupportSheafCohomologyFieldExtensionIso Λ f J E Ω i

/-- On sheaf cohomology the scalar extension isomorphism identifies the arithmetic
Frobenius over the larger field with the indicated power over the original field. -/
theorem compactSheafFieldExtension_power (G : EtaleModules.{0,0} Λ X) :
    ((End.of ((compactSupportSheafFrobenius Λ f J Ω p a q i).app G)) ^ (m+1)).asHom ≫
      (cmp).hom.app G = (cmp).hom.app G ≫
      (compactSupportSheafFrobenius Λ (f') (J') Ω p (a*(m+1)) q' i).app ((P).obj G) := by
  let e : (P).mapCochainComplexPlus ⋙ (C') ≅ (C) :=
    NatIso.ofComponents (compactSupportFieldExtensionIso Λ f J E Ω)
      (fun g ↦ compactSupportFieldExtensionIso_hom_naturality Λ f J E Ω g)
  let A := (End.of (φ) ^ (m+1)).asHom
  have comm : A ≫ e.inv = e.inv ≫ Functor.whiskerLeft (P).mapCochainComplexPlus (φ') := by
    apply NatTrans.ext
    funext K
    let t := (End.of ((φ).app K) ^ (m+1)).asHom
    have ev : A.app K = t := map_end_pow ((evaluation _ _).obj K) (φ) (m+1)
    change A.app K ≫ (e.app K).inv = (e.app K).inv ≫ _
    rw [ev]
    have h := compactSupportFieldExtensionIso_comm Λ f J E Ω p a q m q' K
    change _ ≫ (e.app K).hom = (e.app K).hom ≫ t at h
    exact intertwines_inverse (e.app K) h
  have h := congrArg (fun u ↦ NatTrans.app u G)
    (singlePlusHomologyIso_hom_comm (P) (C) (C') e.symm A (φ') comm i)
  let K := (singlePlus _).obj G
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} Λ) i
  change H.map (A.app K) ≫ (cmp).hom.app G = _ at h
  rw [show A.app K = (End.of ((φ).app K) ^ (m+1)).asHom from
    map_end_pow ((evaluation _ _).obj K) (φ) (m+1),map_end_pow] at h
  exact h

variable {Y : Scheme.{0}} (g : Y ⟶ X) (v : Y ⟶ Spec (.of E))
local notation "H" h:arg j:arg => compactSupportSheafCohomology Λ h j Ω i
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} Λ h
local notation "Fr" => compactSupportSheafFrobenius Λ f J Ω p a q i
local notation "Fr'" h:arg j:arg => compactSupportSheafFrobenius Λ h j Ω p (a*(m+1)) q' i

/-- Realize the sheaf comparison on an arbitrary cartesian chart, so it can
be applied directly to the polynomial quotient chosen over the residue field. -/
theorem compactSheafFieldExtension_of_pullback (cart : IsPullback g v f (specAlgebraMap F E)) :
    ∃ (K : CompactificationOf (Over.mk v)) (c : (H f J) ≅ (pb g) ⋙ (H v K)),
      ∀ G, (End.of ((Fr).app G) ^ (m+1)).asHom ≫ c.hom.app G =
        c.hom.app G ≫ (Fr' v K).app ((pb g).obj G) := by
  let α := cart.isoPullback.hom
  have base : α ≫ (f') = v := cart.isoPullback_hom_snd
  have first : α ≫ pullback.fst f (specAlgebraMap F E) = g := cart.isoPullback_hom_fst
  have : IsIso α := inferInstanceAs (IsIso cart.isoPullback.hom)
  clear_value α
  subst v
  subst g
  let K := (J').restrictOpen α
  let e := compactSupportSheafCohomologyInverseImageIsoOfIsIso Λ (f') (J') Ω i α
  let u := etaleModuleInverseImageCompIso.{0,0} Λ α (pullback.fst f (specAlgebraMap F E))
  let L := (H (α ≫ (f')) K)
  refine ⟨K, (cmp) ≪≫ Functor.isoWhiskerLeft (P) e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight u.symm L, ?_⟩
  intro G
  let eG := e.app ((P).obj G)
  let uG := u.app G
  let x := (End.of ((Fr).app G) ^ (m+1)).asHom
  have h₀ := compactSheafFieldExtension_power Λ f J E Ω i p a q m q' G
  have h₁ := compactSupportSheafCohomologyInverseImageIsoOfIsIso_hom_frobenius
    Λ (f') (J') Ω i α p (a*(m+1)) q' ((P).obj G)
  have h₁' : (Fr' (f') (J')).app ((P).obj G) ≫ eG.inv = eG.inv ≫
      (Fr' (α ≫ (f')) K).app ((pb α).obj ((P).obj G)) := by
    exact intertwines_inverse eG h₁
  have h₂ := (Fr' (α ≫ (f')) K).naturality uG.inv
  change x ≫ (cmp).hom.app G ≫ eG.inv ≫ 𝟙 _ ≫ L.map uG.inv =
    ((cmp).hom.app G ≫ eG.inv ≫ 𝟙 _ ≫ L.map uG.inv) ≫ _
  simp only [Category.id_comp,Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% h₁', h₂]
  rfl

end Sheaf

end DimensionGrowth.Deligne
