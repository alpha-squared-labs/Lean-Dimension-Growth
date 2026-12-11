/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightStalkFibreComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPartStalkCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DirectImageConnectingMap

/-! For a coefficient sheaf defined on the whole curve, the stalk at a
missing point embeds in compact degree one of the open when compact degree
zero of the whole curve vanishes. The injection is natural at every
coefficient precision and compares the two actual Frobenius operators. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable (Λ : Type) [CommRing Λ] {k : Type} [Field k] [Fintype k] {X U Z : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (J : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
  (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
  (parts : Set.range j.base = (Set.range i.base)ᶜ)
local notation "hc" a:arg => compactSupportSheafCohomology Λ f J (AlgebraicClosure k) (a)
local notation "hcU" => compactSupportSheafCohomology Λ (j ≫ f) (J.restrictOpen j) (AlgebraicClosure k) 1
local notation "fr" a:arg => compactSupportSheafFrobenius Λ f J (AlgebraicClosure k) p q card (a)
local notation "frU" => compactSupportSheafFrobenius Λ (j ≫ f) (J.restrictOpen j) (AlgebraicClosure k) p q card 1
local notation "res" => etaleModuleRestriction.{0,0} Λ j
local notation "isoU" => compactSupportSheafCohomologyRestrictOpenIso Λ f J (AlgebraicClosure k) 1 j
local notation "closedPart" => etaleModuleClosedPart Λ i
local notation "ses" G:arg => moduleOpenClosedShortComplex_shortExact Λ j i parts (G)
local notation "δ" G:arg => compactSupportSheafδ Λ f J (AlgebraicClosure k) p q card (ses G) 0 1 (by decide)

/-- The connecting morphism for the open and closed restrictions of
a sheaf on X, with the target computed on U itself. -/
@[expose] def boundaryToOpenCompact :
    (closedPart) ⋙ hc 0 ⟶ (res) ⋙ (hcU) where
  app G := (δ G) ≫ (isoU).inv.app ((res).obj G)
  naturality {G H} a := by
    have h := compactSupportSheafδ_naturality Λ f J (AlgebraicClosure k) p q card (ses G) (ses H)
      (moduleOpenClosedShortComplexMap Λ j i parts a) 0 1 (by decide)
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) ((isoU).inv.naturality ((res).map a))).trans
        (Category.assoc ..).symm)))

local notation "δU" => boundaryToOpenCompact Λ f J p q card j i parts

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
/-- Frobenius compatibility holds before applying the inverse limit. -/
theorem boundaryToOpenCompact_frobenius (G : EtaleModules.{0,0} Λ X) :
    (fr 0).app ((closedPart).obj G) ≫ (δU).app G =
      (δU).app G ≫ (frU).app ((res).obj G) := by
  have h := compactSupportSheafδ_frobenius Λ f J (AlgebraicClosure k) p q card (ses G) 0 1 (by decide)
  have e := comm_inv_of_comm ((isoU).app ((res).obj G)) _ _
    (NatTrans.congr_app (compactSupportSheafCohomologyRestrictOpenIso_hom_frobenius Λ f J (AlgebraicClosure k) 1 j p q card) ((res).obj G))
  change _ ≫ (δ G) ≫ _ = ((δ G) ≫ _) ≫ _
  rw [←Category.assoc,h,Category.assoc,Category.assoc]
  exact congrArg ((δ G) ≫ ·) e

include parts in
/-- For a reduced finite boundary, each closed stalk embeds in the
compact degree-one tower on the open, with Frobenius raised to its
residue degree. -/
theorem exists_boundaryStalkInjection [IsReduced Z] [IsFinite (i ≫ f)]
    (y : X) (hy : y ∈ Set.range i.base) [Finite (X.residueField y)]
    (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} Λ X) (van : ∀ n, IsZero ((hc 0).obj (T.obj n))) :
    ∃ d : ℕ, 0 < d ∧ Nat.card (X.residueField y) = (p^q)^d ∧
      ∃ e : T ⋙ (Scheme.pointSmallEtale (geometricPointAt X y).hom).sheafFiber (A:=ModuleCat.{1} Λ) ⟶ (T ⋙ (res)) ⋙ (hcU),
        (∀ n, Function.Injective (e.app n).hom) ∧ ∀ n, (frobeniusStalk (ModuleCat.{1} Λ) X y (T.obj n)) ≫ e.app n =
          e.app n ≫ (End.of ((frU).app ((res).obj (T.obj n))) ^ d).asHom := by
  obtain ⟨d,hd,count,s,inj,comm⟩ := closedPartStalkCompactSupportInput f J (AlgebraicClosure k) p q card i y hy Λ
  let e : T ⋙ (Scheme.pointSmallEtale (geometricPointAt X y).hom).sheafFiber (A:=ModuleCat.{1} Λ) ⟶
      (T ⋙ (res)) ⋙ (hcU) := Functor.whiskerLeft T (s ≫ (δU)) ≫ (Functor.associator T (res) (hcU)).inv
  have comp (n : ℕᵒᵖ) : e.app n = s.app (T.obj n) ≫ (δU).app (T.obj n) := by simp [e]
  refine ⟨d,hd,count,e,?_,fun n ↦ ?_⟩
  · intro n
    rw [comp]
    let G := T.obj n
    have hd₀ := injective_compactSupportSheafδ Λ f J (AlgebraicClosure k) p q card (ses G) 0 1 (by decide) (van n)
    exact (((isoU).app ((res).obj G)).symm.toLinearEquiv.injective.comp hd₀).comp (inj G)
  let G := T.obj n
  have h : frobeniusStalk (ModuleCat.{1} Λ) X y G ≫ s.app G =
      s.app G ≫ (End.of ((fr 0).app ((closedPart).obj G)) ^ d).asHom := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp,ModuleCat.hom_comp,moduleCat_end_pow_hom]
    exact comm G
  have b := end_pow_comp_of_comm _ _ _ (boundaryToOpenCompact_frobenius Λ f J p q card j i parts G) d
  rw [comp,←Category.assoc,h,Category.assoc,b,Category.assoc]
end DimensionGrowth.Deligne
