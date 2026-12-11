/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiDegreeZeroGerms
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerLimit
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierRegularBoundaryModule
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.Algebra.Category.ModuleCat.Products

/-! Degree-zero finite-support coordinates commute with inverse limits
and with specialization at a character of the integral coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R Ω I : Type} [CommRing R] [Field Ω] [IsSepClosed Ω] {X : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "H" => fourierModuleCohomologyFunctor X R 0
variable (points : I → (Spec (.of Ω) ⟶ X)) [Finite I] [∀ i, IsClosedImmersion (points i)]
local notation "P" i:arg => Scheme.pointSmallEtale (points i)
variable {J : Type} [SmallCategory J]

/-- Taking the limit of degree-zero cohomology gives the product of the
limits of the actual stalk diagrams, for arbitrary transition maps. -/
@[no_expose] def bettiFiniteSupportLimit (T : J ⥤ Sheaf X.smallEtaleTopology M)
    (distinct : Function.Injective fun i ↦ points i default)
    (supp : ∀ j (x : X), (∀ i, x ≠ points i default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (T.obj j))) :
    limit (T ⋙ (H)) ≅ ∏ᶜ (fun i : I ↦ limit (T ⋙ (P i).sheafFiber (A := M))) := by
  let D (i : I) : J ⥤ M := T ⋙ (P i).sheafFiber (A := M)
  let g : T ⋙ (H) ⟶ ∏ᶜ D := Pi.lift (fun i ↦ Functor.whiskerLeft T (bettiDegreeZeroGerm (points i)))
  have proj (j : J) (i : I) : g.app j ≫ (piObjIso D j).hom ≫ Pi.π (fun i ↦ (D i).obj j) i =
      (bettiDegreeZeroGerm (R := R) (points i)).app (T.obj j) := by
    rw [piObjIso_hom_comp_π,← NatTrans.comp_app]
    rw [show g ≫ Pi.π D i = Functor.whiskerLeft T (bettiDegreeZeroGerm (points i)) from Pi.lift_comp_π _ i]
    rfl
  have (j : J) : IsIso (g.app j) := by
    let e := ModuleCat.piIsoPi (fun i ↦ (D i).obj j)
    let t := g.app j ≫ (piObjIso D j).hom ≫ e.hom
    have coord (x) (i : I) : t x i = (bettiDegreeZeroGerm (R := R) (points i)).app (T.obj j) x := by
      exact (ConcreteCategory.congr_hom (by
        dsimp only [t,e]
        rw [Category.assoc,Category.assoc,ModuleCat.piIsoPi_hom_ker_subtype]
        exact proj j i : t ≫ ModuleCat.ofHom (LinearMap.proj i) = _) x)
    have : IsIso t := (ConcreteCategory.isIso_iff_bijective _).mpr (by
      change Function.Bijective (fun x ↦ t x)
      rw [show (fun x ↦ t x) = _ from funext fun x ↦ funext (coord x)]
      exact bettiDegreeZeroGerms_bijective points (T.obj j) distinct (supp j))
    exact IsIso.of_isIso_comp_right (g.app j) ((piObjIso D j).hom ≫ e.hom)
  have := NatIso.isIso_of_isIso_app g
  exact HasLimit.isoOfNatIso (asIso g) ≪≫ PreservesProduct.iso (lim (J := J) (C := M)) D

open ArtinSchreierTwist.FiniteCoefficients EndpointOrthogonality in
/-- A finite support with a regular integral tower at each point contributes
one dimension per point after any scalar specialization to a field. -/
theorem bettiFiniteSupport_specialization_rank {k : Type} [Field k] [Fintype k]
    (T : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} (Integral k)))
    (distinct : Function.Injective fun i ↦ points i default)
    (supp : ∀ j (x : X), (∀ i, x ≠ points i default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (T.obj j)))
    (stalk : ∀ i, Nonempty (regularCoefficientDiagram k ≅ T ⋙ (P i).sheafFiber))
    {L : Type} [Field L] (η : Integral k →+* L) :
    Module.finrank L ((ModuleCat.extendScalars.{0,0,0} η).obj
      (limit (T ⋙ fourierModuleCohomologyFunctor X (Integral k) 0))) = Nat.card I := by
  let e := bettiFiniteSupportLimit points T distinct supp ≪≫
    Pi.mapIso (fun i ↦ ((regularCoefficientLimit k) ≪≫ HasLimit.isoOfNatIso (stalk i).some).symm) ≪≫
    ModuleCat.piIsoPi (fun _ : I ↦ ModuleCat.of (Integral k) (Integral k))
  exact regularBoundary_specialization_finrank e.toLinearEquiv η

end DimensionGrowth
