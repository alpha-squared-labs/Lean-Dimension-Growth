/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZeroBaseChange.ModuleTraceDegreeSmallEtale
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit

/-! Transfer of boundary vanishing along a finite étale cover of the interior.
Only the degree of the interior cover needs to be invertible. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem unitMultiple {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] (d : ℕ) (unit : IsUnit (d : R)) (M : C) : IsIso (d • 𝟙 M) := by
  rw [← Nat.cast_smul_eq_nsmul R, ← unit.unit_spec]
  refine ⟨⟨(↑(unit.unit⁻¹) : R) • 𝟙 M, ?_, ?_⟩⟩ <;>
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,smul_smul,
      Units.mul_inv, Units.inv_mul, one_smul]

variable {X Y : Scheme.{0}} (Λ : Type) [CommRing Λ] (f : X ⟶ Y) [IsFinite f] [Etale f]
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (unit : IsUnit (d : Λ))
local notation "G" => etaleModuleDirectImage.{0,0} Λ f
local notation "P" => etaleModuleInverseImage.{0,0} Λ f
local notation "RF" h:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ h
local notation "L" h:arg => etaleModuleDerivedInverseImage.{0,0} Λ h
local notation "C₀" U:arg => Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ (Scheme.smallEtaleTopology U)
local notation "s" U:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ U) 0

/-- Trace splits the coefficient unit off the actual finite direct image of the upstairs unit. -/
def frequencyTrace_constantRetract : Retract (C₀ Y) ((G).obj (C₀ X)) := by
  have := unitMultiple d unit (C₀ Y)
  have split := exists_etaleModule_unit_comp_eq_id_of_isIso_nsmul.{0,0} Λ f d (C₀ Y)
  let c := (etaleModuleInverseImageConstantIso.{0,0} Λ f).app (ModuleCat.of Λ (ULift.{1} Λ))
  exact (Retract.mk ((etaleModuleInverseImageAdj.{0,0} Λ f).unit.app (C₀ Y)) split.choose split.choose_spec).trans (Retract.ofIso ((G).mapIso c))

/-- Every unbounded torsion-coefficient input is a retract of its finite
direct image after pullback to the interior cover. -/
def frequencyTrace_derivedRetract (tors : IsAddTorsion Λ) (K : DerivedCategory (EtaleModules.{0,0} Λ Y)) :
    Retract K ((RF f).obj ((L f).obj K)) := by
  let u := (etaleDerivedTensorLeftUnitIso Λ Y (etaleDerivedEquivalenceSingleConstantIso Λ Y)).app K
  let v := (etaleDerivedTensorLeftUnitIso Λ X (etaleDerivedEquivalenceSingleConstantIso Λ X)).app ((L f).obj K)
  exact ((Retract.ofIso u.symm).trans (finiteDirectImageTensorRetract Λ f tors (C₀ X)
    (frequencyTrace_constantRetract Λ f d unit) K)).trans (Retract.ofIso ((RF f).mapIso v))

include unit in
/-- For a commuting compactification square, vanishing after observing the
finite direct image of the upstairs boundary implies vanishing downstairs. -/
theorem frequencyTrace_boundary {S T : Scheme.{0}} (j : Y ⟶ S) (i : X ⟶ T) (π : T ⟶ S)
    (w : f ≫ j = i ≫ π) (tors : IsAddTorsion Λ) (K : DerivedCategory (EtaleModules.{0,0} Λ Y))
    {Z : Type*} [Category* Z] [HasZeroMorphisms Z] (O : DerivedCategory (EtaleModules.{0,0} Λ S) ⥤ Z)
    (hz : IsZero (O.obj ((RF π).obj ((RF i).obj ((L f).obj K))))) : IsZero (O.obj ((RF j).obj K)) := by
  let ret := compactSquareDirectImageRetract Λ f j i π w ((L f).obj K) (frequencyTrace_derivedRetract Λ f d unit tors K)
  exact hz.of_retract (ret.map O)

end DimensionGrowth.Fourier
