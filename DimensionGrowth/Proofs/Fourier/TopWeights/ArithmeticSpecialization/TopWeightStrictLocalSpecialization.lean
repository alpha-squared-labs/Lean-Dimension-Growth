/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightStrictLocalParameter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import StacksFrontier.AlgebraicGeometry.ProEtale.Site.GeometricPointStalk

/-! Specializations lift to a chosen geometric parameter chart when the
arithmetic strict localization factors through the given lift of the point. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) {X Y : Scheme.{0}} (hX : B.Contains X) (hY : B.Contains Y)
    (f : Y ⟶ X) (y : GeometricPoint Y)
local notation "x₀" => y.map f
local notation "H₀" => strictHenselization B X hX (x₀)
local notation "H₁" => strictHenselization B Y hY y
local notation "π₀" => strictHenselizationToBase B X hX (x₀)
local notation "π₁" => strictHenselizationToBase B Y hY y
local notation "p₀" => geometricPointToStrictHenselization B X hX (x₀)
local notation "p₁" => geometricPointToStrictHenselization B Y hY y
local notation "c₀" => strictHenselizationSquareMap B hY hX f y

/-- A pointed lift of the arithmetic strict localization gives a section of
the canonical morphism of strict localizations, over the specified lift. -/
theorem strictParameter_specializationSection (v : (H₀) ⟶ Y) (base : v ≫ f = (π₀))
    (marked : (p₀) ≫ v = y.hom) :
    ∃ a : (H₀) ⟶ (H₁), a ≫ (c₀) = 𝟙 (H₀) ∧ a ≫ (π₁) = v ∧ (p₀) ≫ a = (p₁) := by
  have : WeaklyEtale (π₁) := weaklyEtale_strictHenselizationToBase B Y hY y
  have : WeaklyEtale (π₀) := weaklyEtale_strictHenselizationToBase B X hX (x₀)
  have closed := geometricPointToStrictHenselization_closedPoint B X hX (x₀)
  obtain ⟨a,⟨ha,ap⟩,_⟩ := exists_lift_of_strictlyHenselian_of_weaklyEtale (π₁) v (p₀) closed
    (p₁) ((geometricPointToStrictHenselization_comp B Y hY y).trans marked.symm)
  refine ⟨a,?_,ha,ap⟩
  apply (exists_lift_of_strictlyHenselian_of_weaklyEtale (π₀) (π₀) (p₀) closed (p₀) rfl).unique
  · constructor
    · rw [Category.assoc,strictHenselizationSquareMap_comp,← Category.assoc,ha,base]
    · rw [← Category.assoc,ap,geometricPointToStrictHenselization_strictHenselizationSquareMap]
  · exact ⟨Category.id_comp _,Category.comp_id _⟩

/-- Every geometric generization in the arithmetic strict localization
comes from one in the chosen chart with exactly the same geometric field. -/
theorem strictParameter_liftSpecializationPoint (v : (H₀) ⟶ Y) (base : v ≫ f = (π₀))
    (marked : (p₀) ≫ v = y.hom) (t : GeometricPoint (H₀)) :
    ∃ u : GeometricPoint (H₁), u.map (c₀) = t := by
  obtain ⟨a,ha,_,_⟩ := strictParameter_specializationSection B hX hY f y v base marked
  refine ⟨t.map a,?_⟩
  rw [← GeometricPoint.map_comp,ha]
  cases t
  simp [GeometricPoint.map]

end DimensionGrowth.Deligne
