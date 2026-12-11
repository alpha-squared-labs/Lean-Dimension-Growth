/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteTraceDescent
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityBoundaryLift
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseChartSquare
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget

/-! Trace descent to the unique boundary lift on the reciprocal compactification
of a fixed-frequency Artin–Schreier input cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] [Nontrivial R] (k : Type) [Field k] [Fintype k]
variable {W : Type} [CommRing W] [Nontrivial W] [Algebra k W]
local notation "q" => Fintype.card k
local notation "phaseCover" r:arg => siteObject k r (finiteEtale_fibre k W r).1

/-- The actual étale morphism used to define the phase has constant degree |k|. -/
theorem frequencyTrace_coverRank (r : W) : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (phaseCover r).hom (q) :=
  (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module W (Cover k r) (q)).2
    (Module.isFiniteLocallyFreeOfRank_of_basis (finiteEtale_fibre k W r).2.some)

variable [Algebra R W] (ξ : R) (y : Rˣ) (x : Wˣ) (hx : algebraMap R W ξ = (x : W))
local notation "yW" => Units.map (algebraMap R W).toMonoidHom y
local notation "r" => ((x⁻¹ * (yW) : Wˣ) : W)
local notation "g" => (phaseCover (r)).hom
local notation "i" => phaseReciprocalInclusion k ξ y x hx
local notation "j" => Spec.algebraMap R W
local notation "π" => Spec.algebraMap R (AdjoinRoot (infinityFinitePolynomial (q) ξ y))
variable (Λ : Type) [CommRing Λ] (unit : IsUnit (Fintype.card k : Λ)) (tors : IsAddTorsion Λ)
    (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (CommRingCat.of W))))
    (z : GeometricPoint (Spec (CommRingCat.of R))) (bd : (Spec.preimage z.hom).hom ξ = 0) (n : ℤ)
local notation "lift₀" => infinityBoundaryLift (q) Fintype.card_pos ξ y z.hom bd
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f

include unit tors in
/-- On the actual finite compactification, vanishing at the single lifted
boundary point implies vanishing downstairs in the same degree. -/
theorem frequencyTrace_coverBoundary
    (hz : IsZero ((Scheme.pointSmallEtale (lift₀)).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((pf (i)).obj ((pb (g)).obj K))))) :
    IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((pf (j)).obj K))) := by
  have := frequencyTrace_coverRank k (r)
  have : IsFinite (g) := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap W (Cover k (r))))).2
    exact RingHom.finite_algebraMap.mpr (Module.Finite.of_basis (finiteEtale_fibre k W (r)).2.some)
  let O := DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of R))) n ⋙
    (Scheme.pointSmallEtale z.hom).sheafFiber
  have e := infinityFiniteBoundaryStalkIso (q) Fintype.card_pos ξ y Λ z bd ((pf (i)).obj ((pb (g)).obj K)) n
  exact frequencyTrace_boundary Λ (g) (q) unit (j) (i) (π) (phaseReciprocalSquare k ξ y x hx).w.symm
    tors K O (hz.of_iso e)

end DimensionGrowth.Fourier
