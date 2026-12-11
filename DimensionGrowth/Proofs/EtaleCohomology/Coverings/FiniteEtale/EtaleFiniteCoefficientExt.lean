/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingHypercohomology
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit

/-! Étale module Ext from the rank-one constant sheaf over an arbitrary
coefficient ring, with the abelian cohomology universe used by Stacks. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasExt.standard
variable {R : Type} [CommRing R] (X : Scheme.{0})
local notation "M" => ModuleCat.{0} R
local notation "J" => X.smallEtaleTopology
local notation "Γₘ" => (sheafSections (J) M).obj (op (baseObject X))
local notation "C" => (constantSheaf (J) M).obj (ModuleCat.of R R)
local notation "U" => forget₂ M AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}
local notation "liftAb" => sheafCompose (J) AddCommGrpCat.uliftFunctor.{1,0}

/-- Terminal sections, read as abelian groups, are corepresented by the rank-one constant module. -/
def sectionsConstantHom :
    (Γₘ) ⋙ (U) ≅ preadditiveCoyoneda.obj (op (C)) := by
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  let adj := constantSheafAdj (J) M t
  have : (constantSheaf (J) M).Additive := adj.left_adjoint_additive
  let e (G : Sheaf (J) M) := ((adj.homAddEquiv (ModuleCat.of R R) G).trans ModuleCat.homAddEquiv).trans
    ((LinearMap.ringLmapEquivSelf R R _).toAddEquiv.trans AddEquiv.ulift.symm)
  refine (NatIso.ofComponents (fun G ↦ (e G).toAddCommGrpIso) ?_).symm
  intro F G f
  ext x
  change (C) ⟶ F at x
  change ULift.up ((adj.homEquiv _ G (x ≫ f)) (1 : R)) =
    ULift.up (f.hom.app (op (baseObject X)) ((adj.homEquiv _ F x) (1 : R)))
  rw [Adjunction.homEquiv_naturality_right]
  rfl

local instance finiteCoefficientSheafHasExt : HasExt.{1} (Sheaf (J) AddCommGrpCat.{1}) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} (J) AddCommGrpCat.{1}
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} (J) AddCommGrpCat.{1}
  exact hasExt_of_enoughInjectives.{1} _

/-- Ext from the rank-one constant module, naturally in the coefficients,
computes ordinary module-valued derived sections after lifting the group universe. -/
def constantModuleExt_sectionsNat (q : ℕ) :
    Abelian.extFunctorObj (C) q ≅ (Γₘ).rightDerived q ⋙ (U) := by
  have : PreservesFiniteLimits ((Γₘ) ⋙ (U)) := preservesFiniteLimits_of_natIso (sectionsConstantHom (R := R) X).symm
  exact ModuleSheafCohomology.extFunctorObjIsoRightDerived _ _ (sectionsConstantHom (R := R) X) q ≪≫
    Functor.rightDerivedCompIso (Γₘ) (U) q

/-- The cohomology group at the original coefficient size. -/
def constantModuleExt_sections (G : Sheaf (J) M) (q : ℕ) :
    Abelian.Ext.{1} (C) G q ≃+ ↑(((Γₘ).rightDerived q).obj G) :=
  ((constantModuleExt_sectionsNat (R := R) X q).app G).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift

/-- The comparison intertwines postcomposition in Ext and derived sections
of the given coefficient map. -/
theorem constantModuleExt_sections_natural {G H : Sheaf (J) M} (f : G ⟶ H) (q : ℕ)
    (h : Abelian.Ext.{1} (C) G q) :
    constantModuleExt_sections X H q (h.comp (Abelian.Ext.mk₀ f) (add_zero _)) =
      ((Γₘ).rightDerived q).map f (constantModuleExt_sections X G q h) := by
  let e := constantModuleExt_sectionsNat (R := R) X q
  let P := (Γₘ).rightDerived q
  have h₀ := e.hom.naturality f
  have h₁ := DFunLike.congr_fun (congrArg (fun b ↦ AddCommGrpCat.Hom.hom b) h₀) h
  change ((e.hom.app H) (((Abelian.extFunctorObj (C) q).map f) h)).down =
    (P.map f) (((e.hom.app G) h).down)
  exact congrArg (fun x : ULift.{1} (P.obj H) ↦ x.down) h₁

/-- No flatness of the coefficient ring over the integers is needed. This
comparison applies to each torsion coefficient level, including prime powers. -/
def constantModuleExt_liftedCohomology (G : Sheaf (J) M) (q : ℕ) :
    Abelian.Ext.{1} (C) G q ≃+ Sheaf.H.{1} ((liftAb).obj (underlyingAbelian G)) q := by
  have := (smallEtaleCoefficientLiftProperties X).1
  have := (smallEtaleCoefficientLiftProperties X).2
  exact (constantModuleExt_sections X G q).trans
    ((EndpointOrthogonality.geometricModuleDerivedSections G q).addCommGroupIsoToAddEquiv.trans
      (Stacks.Cohomology.CoefficientLift.sheafHUliftAddEquiv.{0,0,1,1} (J) (underlyingAbelian G) q))

end DimensionGrowth.EtaleNearbyCycles
