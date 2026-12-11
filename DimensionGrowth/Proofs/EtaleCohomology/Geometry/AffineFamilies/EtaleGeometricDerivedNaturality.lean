/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedFrobenius
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExtNaturality

/-! Naturality of geometric compact cohomology on the arithmetic coefficient tower. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

variable (R : Type) [CommRing R] {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (n : ℕ)
local notation "πk" => fieldBaseChangeProj (Over.mk j.toBase) Ω
local notation "Jk" => (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology
local notation "L" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "M" => ModuleCat.{1} R
local notation "U" => forget₂ (M) AddCommGrpCat.{1}
local notation "liftM" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
local notation "E" => geometricCompactModule j.immersion R (πk) ⋙ extFunctorObj (constantModuleSheaf R (Jk)) n
local notation "H" => extensionByZero j.immersion R ⋙ sheafCompose j.space.smallEtaleTopology
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ arithmeticPullback (πk) AddCommGrpCat.{0} ⋙
    Sheaf.functorH.{0,0} (Jk) n
local notation "D" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} R X) 0 ⋙
  compactSupportFrobeniusFunctor.{0,0} R f j Ω ⋙ DerivedCategory.Plus.homologyFunctor (M) (n : ℤ)

/-- The finite-level comparison with the derived complex is a natural isomorphism on
the category of arithmetic coefficients. -/
def geometricCompactDerivedIso : (H) ⋙ (L) ≅ (liftM) ⋙ (D) ⋙ (U) :=
  geometricCompactModuleExtIso j.immersion R (πk) n ≪≫ (NatIso.ofComponents
    (F := (liftM) ⋙ (D) ⋙ (U)) (G := (E))
    (fun F => compactSupportFrobeniusSingleIsoExt R f j Ω ((liftM).obj F) n)
    (fun u => compactSupportFrobeniusSingleIsoExt_hom_naturality R f Ω j ((liftM).map u) n)).symm

theorem geometricCompactDerivedIso_apply (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (x : ↑((H).obj F)) :
    (geometricCompactDerivedIso R Ω f j n).hom.app F (ULift.up x) =
      geometricCompactDerivedEquiv (Ω := Ω) R f j F n x := by
  simp only [geometricCompactDerivedIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    NatIso.ofComponents_inv_app, AddCommGrpCat.comp_apply, geometricCompactDerivedEquiv,
    AddEquiv.trans_apply]
  exact congrArg (fun z => (compactSupportFrobeniusSingleIsoExt R f j Ω ((liftM).obj F) n).inv z)
    (geometricCompactModuleExtIso_apply j.immersion R (πk) n F x)

variable [Fintype k] (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p]
  (hcard : Fintype.card k = p ^ l) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)
local notation "sk" => IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
local notation "C" => extensionByZero j.immersion R ⋙ sheafCompose j.space.smallEtaleTopology
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
local notation "δ" => Functor.whiskerLeft (C) (deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
  (baseChangedConstantIso_projection (sk) σ.symm) n)
local notation "φ" => Functor.whiskerLeft (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} R X) 0)
  (Functor.whiskerRight (canonicalCompactSupportFrobeniusNatTrans.{0,0} R f j Ω p l hcard)
    (DerivedCategory.Plus.homologyFunctor (M) (n : ℤ)))

include hσ in
/-- The comparison commutes with the two independently defined natural Frobenius
endomorphisms on arithmetic coefficients. -/
theorem geometricCompactDerivedIso_frobenius :
    Functor.whiskerRight (δ) (L) ≫ (geometricCompactDerivedIso R Ω f j n).hom =
      (geometricCompactDerivedIso R Ω f j n).hom ≫
        Functor.whiskerLeft (liftM) (Functor.whiskerRight (φ) (U)) := by
  apply NatTrans.ext
  funext F
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨x⟩ := x
  exact (geometricCompactDerivedIso_apply R Ω f j n F _).trans
    ((geometricCompactDerivedEquiv_frobenius R f j p l hcard σ hσ F n x).trans
      (congrArg (fun z => (U).map ((φ).app ((liftM).obj F)) z)
        (geometricCompactDerivedIso_apply R Ω f j n F x).symm))

end DimensionGrowth.EtaleSiteComparison
