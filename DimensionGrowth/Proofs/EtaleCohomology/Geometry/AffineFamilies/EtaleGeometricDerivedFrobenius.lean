/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactFrobeniusAdjunction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportFrobeniusTwist

/-! Comparison of the original geometric compact groups with the
derived compactly supported Frobenius of Stacks on a compactification. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard isMonoidal_W_etaleModules

variable (R : Type) [CommRing R] {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
local notation "F₁" F:arg => (sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj F
local notation "Yk" => Over.mk j.toBase
local notation "πk" => fieldBaseChangeProj (Yk) Ω
local notation "sk" => IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
local notation "K" F:arg => (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj (F₁ F)
local notation "H" F:arg n:arg => ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) n).obj
  ((compactSupportFrobeniusFunctor.{0,0} R f j Ω).obj (K F)))
local notation "U" => forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}

/-- The geometric compact group with original small coefficients is the
cohomology of the Stacks derived compact-support complex of the
arithmetic sheaf placed in degree zero. -/
@[expose] def geometricCompactDerivedEquiv (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    ((arithmeticPullback (πk) AddCommGrpCat.{0}).obj (compactAbelianSheaf j.immersion F)).H.{0} n ≃+
      ((U).obj (H F (n : ℤ))) :=
  (geometricCompactModuleExt j.immersion R (πk) F n).trans
    ((compactSupportFrobeniusSingleIsoExt R f j Ω (F₁ F) n).symm.addCommGroupIsoToAddEquiv)

variable (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (hcard : Fintype.card k = p ^ l)
  (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)

private theorem inverse_equiv_conj {G E : AddCommGrpCat.{1}} (c : G ≅ E) (t : G ⟶ G)
    (z w : E) (h : w = c.hom (t (c.inv z))) :
    c.symm.addCommGroupIsoToAddEquiv w = t (c.symm.addCommGroupIsoToAddEquiv z) := by
  rw [h]
  exact ConcreteCategory.congr_hom c.hom_inv_id (t (c.inv z))

include hσ in
/-- In every degree the geometric derived comparison intertwines the
deck operator on the original compact group with the canonical Stacks
Frobenius on the derived compact-support complex. -/
theorem geometricCompactDerivedEquiv_frobenius
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ)
    (x : ((arithmeticPullback (πk) AddCommGrpCat.{0}).obj (compactAbelianSheaf j.immersion F)).H.{0} n) :
    geometricCompactDerivedEquiv R f j F n ((deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
      (baseChangedConstantIso_projection (sk) σ.symm) n).app (compactAbelianSheaf j.immersion F) x) =
      (U).map (canonicalCompactSupportFrobeniusGroup.{0,0} R f j Ω p l hcard (K F) n)
        (geometricCompactDerivedEquiv R f j F n x) := by
  let c := compactSupportFrobeniusSingleIsoExt R f j Ω (F₁ F) n
  let z := geometricCompactModuleExt j.immersion R (πk) F n x
  let d := (deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
    (baseChangedConstantIso_projection (sk) σ.symm) n).app (compactAbelianSheaf j.immersion F)
  let t := (U).map (canonicalCompactSupportFrobeniusGroup.{0,0} R f j Ω p l hcard (K F) n)
  simp only [geometricCompactDerivedEquiv, AddEquiv.trans_apply]
  refine inverse_equiv_conj c t z (geometricCompactModuleExt j.immersion R (πk) F n (d x)) ?_
  exact (geometricCompactModuleExt_stacksAdjunction R j.immersion p l hcard σ hσ j.toBase F n x).trans
    (compactSupportFrobeniusSingleIsoExt_canonical_apply R f j Ω p l hcard (F₁ F) n z).symm

end DimensionGrowth.EtaleSiteComparison
