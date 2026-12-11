/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneStrictCoefficientField
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricOrderRows

/-! Arithmetic strict localizations of the parameter scheme factor through
its geometric base change. This transfers the local systems on the geometric
open to the entire strict localization at every arithmetic point. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω]
    {X Y : Scheme.{0}} {f : X ⟶ Spec (.of K)} {b : Y ⟶ X} {g : Y ⟶ Spec (.of Ω)}
    (sq : IsPullback b g f (Spec.algebraMap K Ω)) (B : BigEtaleSite.{0}) (hX : B.Contains X)
    (s : GeometricPoint X)
local notation "H" => strictHenselization B X hX s
local notation "π" => strictHenselizationToBase B X hX s
local notation "O" => ↥(etaleLocalRing B X hX s)

include sq in
/-- All constants of a separable algebraic extension may be lifted at once,
over the original structure map into the strict henselian local ring. -/
theorem strictParameter_geometricLift : ∃ v : (H) ⟶ Y, v ≫ b = (π) := by
  let u : K →+* (O) := (Spec.preimage ((π) ≫ f)).hom
  let : Algebra K (O) := u.toAlgebra
  obtain ⟨lift⟩ := exists_algHom_separableClosure_of_henselianLocalRing K (O)
  let j : Ω →ₐ[K] (O) := lift.comp (IsSepClosed.lift : Ω →ₐ[K] SeparableClosure K)
  let t := Spec.map (CommRingCat.ofHom j.toRingHom)
  have eq : (π) ≫ f = t ≫ Spec.algebraMap K Ω := by
    rw [← Spec.map_preimage ((π) ≫ f), ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ (j.commutes c).symm))
  exact ⟨sq.lift (π) t eq,sq.lift_fst ..⟩

include sq in
/-- Finite type local constancy on the geometric base change gives finite
type local constancy on the arithmetic strict localization, in the given
coefficient ring and without a change of compactification. -/
theorem strictParameter_lisse_of_geometric (R : Type) [CommRing R] (M : EtaleModules.{0,0} R X)
    (lisse : IsFiniteTypeLocallyConstant R Y.smallEtaleTopology ((etaleModuleInverseImage R b).obj M)) :
    IsFiniteTypeLocallyConstant R (H).smallEtaleTopology ((etaleModuleInverseImage R (π)).obj M) := by
  obtain ⟨v,hv⟩ := strictParameter_geometricLift sq B hX s
  rw [← hv]
  exact isFiniteTypeLocallyConstant_congr _ R ((etaleModuleInverseImageCompIso R v b).app M).symm
    (isFiniteTypeLocallyConstant_sheafPullback Y.smallEtaleTopology (H).smallEtaleTopology R
      (Stacks.EtaleCohomology.smallEtaleBaseChange v) (CoverPreserving.of_isContinuous _ _ _) _ lisse)

end DimensionGrowth.Deligne
