/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightExactMonodromyTowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightExactCoefficientActions
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticMonodromyContinuity
import Mathlib.RingTheory.Flat.Localization

/-! Realizability passes through a levelwise exact triple of the original
character-order sheaf towers on a lisse parameter stratum. Finiteness and
continuity of the resulting middle action are obtained along with its one
global arithmetic companion. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X : Scheme.{0}} [IrreducibleSpace X] (unib : IsGeometricallyUnibranch X) (x : GeometricPoint X)
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{1} (O))
local notation "frac" F:arg => arithmeticMonodromyFraction (Q) x (F)
local notation "fib" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))
local notation "atₓ" a:arg d:arg => ((fib).map ((a).app d)).hom
local notation "real₀" => ι.comp (algebraMap ℚ_[2] Coeff)

variable {K : Type} [Field K] [Finite K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

/-- Finite-dimensional rationalized monodromy of the integral tower, with
the realizability predicate used on the marked parameter stratum. -/
@[expose] def isRealizableCharacterTower (F : ℕᵒᵖ ⥤ Sh) : Prop :=
  ∃ h : Module.Finite (L) (frac F).V, letI := h
    IsIotaRealizable f x (real₀)
      (restrictScalarsRep (Module.finBasis ℚ_[2] (L)) (monodromyMatrixRepresentation (frac F) (Module.finBasis (L) _)))

local notation "real" F:arg => isRealizableCharacterTower ι ψ x f (F)
local notation "lisse" F:arg => ∀ d, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) X.smallEtaleTopology ((F).obj d)
local notation "finiteₓ" F:arg => ∀ d, Finite ((fib).obj ((F).obj d))

include unib in
/-- A levelwise exact triple of rationally lisse arithmetic towers with
finite stalks at each precision carries realizability from both adjacent
terms to the middle, even when the arrows have nonzero kernels. -/
theorem isRealizableCharacterTower_of_exact {A M C : ℕᵒᵖ ⥤ Sh} (a : A ⟶ M) (c : M ⟶ C)
    (la : lisse A) (lm : lisse M) (lc : lisse C) (fa : finiteₓ A) (fm : finiteₓ M) (fc : finiteₓ C)
    (seq : ∀ d, Function.Exact (atₓ a d) (atₓ c d))
    (source : real A) (target : real C) : real M := by
  obtain ⟨hA,rA⟩ := source
  obtain ⟨hC,rC⟩ := target
  have flat : letI := (Q).toAlgebra; Module.Flat (O) (L) := by
    let := (Q).toAlgebra
    have := characterField_isLocalization ι ψ
    exact IsLocalization.flat (L) (Algebra.algebraMapSubmonoid (O) (nonZeroDivisors ℤ_[2]))
  let α := arithmeticMonodromyFractionMap (Q) x a
  let β := arithmeticMonodromyFractionMap (Q) x c
  have ex : Function.Exact α.hom.hom β.hom.hom := arithmeticMonodromyFractionMap_exact (Q) x unib a c flat la lm lc seq fa
  have hM : Module.Finite (L) (frac M).V := finiteDimensional_of_function_exact ex
  have ct (D : ℕᵒᵖ ⥤ Sh) (ld : lisse D) (fd : finiteₓ D) [Module.Finite (L) (frac D).V] :
      Continuous (restrictScalarsRep (Module.finBasis ℚ_[2] (L)) (monodromyMatrixRepresentation (frac D)
        (Module.finBasis (L) _))) := by
    apply characterMonodromy_continuousRestriction
    intro m
    have := fd m
    have := isIso_monodromyToGeometricStalk unib (Iso.refl (finiteEtaleFiberFunctor x)) (D.obj m) (ld m)
    let e : (arithmeticMonodromyTower x D).V.obj m ≅ (fib).obj (D.obj m) :=
      asIso (monodromyToGeometricStalk (Iso.refl (finiteEtaleFiberFunctor x)) (D.obj m).obj)
    exact Finite.of_injective _ e.toLinearEquiv.injective
  refine ⟨hM,?_⟩
  exact exactCoefficientActions_realizable (Module.finBasis ℚ_[2] (L)) f x (real₀) α β ex
    (Module.finBasis (L) _) (Module.finBasis (L) _) (Module.finBasis (L) _)
    (ct A la fa) (ct M lm fm) (ct C lc fc) rA rC

end DimensionGrowth.Deligne
