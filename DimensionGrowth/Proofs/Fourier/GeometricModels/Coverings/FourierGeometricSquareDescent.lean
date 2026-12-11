/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRingedDeckSquare
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySquareQ
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDerivedBaseChangeUnboundedResolution

/-! Equality of the two descended étale base-change transformations.
The normalization is checked after their actual right-derived unit. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

variable (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
local notation "G" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g g' f' w
local notation "U" => etaleModuleDerivedBaseChangeUnbounded.{0,0} Λ f g g' f' w
local notation "C₀" => etaleModuleComplexBaseChangeUnbounded.{0,0} Λ f g g' f' w
local notation "G₀" => etaleModuleBaseChangeGeneral.{0,0} Λ f g g' f' w
local notation "P" => etaleModuleDerivedInverseImage.{0,0} Λ g
local notation "c" => (etaleModuleInverseImage.{0,0} Λ g).mapDerivedCategoryFactors
local notation "q" => etaleModuleDirectImage.{0,0} Λ f
local notation "cx" F:arg => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "deg" τ:arg => NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)
variable (J : CochainComplex (EtaleModules.{0,0} Λ X) ℤ)

/-- The comparison of the two normalizations on cochains, including the
composition isomorphisms in the definition of the unbounded square. -/
theorem phaseSquare_complex_eq : (C₀).app J = (deg (G₀)).app J := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have term : ((C₀).app J).f n = (etaleModuleBaseChange.{0,0} Λ f f' g g' w.symm).app (J.X n) := by
    rw [etaleModuleComplexBaseChangeUnbounded_eq]
    obtain ⟨β, hβ⟩ : ∃ β, β = etaleModuleBaseChange.{0,0} Λ f f' g g' w.symm := ⟨_, rfl⟩
    rw [← hβ]
    exact Stacks.DerivedCategorySquare.mapHomologicalComplexCompIso_natTrans_app_f _ _ _ _ β J n
  exact term.trans (NatTrans.congr_app (phaseSheafBaseChange_eq Λ f g f' g' w) (J.X n))

/-- The descended square on étale modules agrees with the geometric
unbounded base change for every commutative square and every complex. -/
theorem phaseSquare_unbounded_eq : (U) = (G) := by
  apply Functor.rightDerived_ext _ (etaleModuleDerivedBaseChangeUnboundedUnit.{0,0} Λ f g)
    (HomologicalComplex.quasiIso (EtaleModules.{0,0} Λ X) (ComplexShape.up ℤ))
  apply NatTrans.ext
  funext K
  change (etaleModuleDerivedBaseChangeUnboundedUnit.{0,0} Λ f g).app K ≫ (U).app (DerivedCategory.Q.obj K) =
    (etaleModuleDerivedBaseChangeUnboundedUnit.{0,0} Λ f g).app K ≫ (G).app (DerivedCategory.Q.obj K)
  rw [etaleModuleDerivedBaseChangeUnboundedUnit_app]
  have hu := etaleModuleDerivedBaseChangeUnbounded_fac Λ f g g' f' w K
  have hg := etaleModuleDerivedBaseChange_fac_general Λ f g g' f' w K
  rw [phaseSquare_complex_eq] at hu
  apply (cancel_epi ((c).inv.app ((cx (q)).obj K))).mp
  rw [hu,Iso.inv_hom_id_app_assoc]
  exact hg.symm

end DimensionGrowth.Fourier
