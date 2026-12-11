/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldCoordinateEquivalence
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldCoordinateComparison
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionIntegerLevels

/-! Geometric Fourier inversion and the equivalence on the full bounded
constructible categories on the actual extension-field vector space. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ)
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "P" => vectorBoundedConstructible Ω m Λ
local notation "F" => fieldVectorFourierTransform k Ω m Λ ψ B o j
local notation "jΩ" => (IsCofiltered.nonempty.some : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
local notation "H" => fieldBoundedCoordinateFourier k Ω m ψ B o (jΩ)
local notation "u" => fieldVectorFourier_coordinateIso k Ω m Λ ψ B o j (jΩ)

/-- Restriction of the base-changed geometric transform to all bounded
constructible objects and their morphisms over Ω. -/
@[expose] def fieldBoundedVectorFourier :
    (P).FullSubcategory ⥤ (P).FullSubcategory :=
  (P).lift ((P).ι ⋙ (F)) fun X ↦ by
    obtain ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,co⟩ := ((H).obj X).property
    let e (q : ℤ) := (DerivedCategory.Plus.homologyFunctor _ q).mapIso ((u).app X.obj)
    exact ⟨⟨⟨a,fun q h ↦ (lo q h).of_iso (e q)⟩,⟨b,fun q h ↦ (hi q h).of_iso (e q)⟩⟩,
      fun q ↦ (IsConstructibleEtaleModule Λ).prop_of_iso (e q).symm (co q)⟩
local notation "G" => fieldBoundedVectorFourier k Ω m Λ ψ B o j

/-- The two bounded realizations agree naturally in the geometric input. -/
def fieldBoundedVectorFourier_coordinateIso : (G) ≅ (H) := by
  apply ((P).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (P).ι (u)

variable (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "A" => MvPolynomial (Fin m) Ω
local notation "V" => Spec (.of (A))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "O" => orientationTwist k Λ (A) jl m (𝟙_ (Sh))
local notation "ex" => isExactTensorRight_of_isLocallyFreeEtaleModule
  (orientationTwist_locallyFree k Λ (A) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
include j sum in
/-- The square of the base-changed geometric transform is the original orientation
twist followed by vector negation, naturally on all bounded constructible Ω-inputs. -/
def fieldVectorFourier_squareOrientation :
    (P).ι ⋙ (F) ⋙ (F) ≅ (P).ι ⋙ etaleModuleDerivedTensorRight Λ (O) (ex) ⋙
      etaleModuleDerivedDirectImage.{0,0} Λ (vectorNegation Ω m) :=
  Functor.isoWhiskerLeft (P).ι (Functor.isoWhiskerRight (u) (F) ≪≫
    Functor.isoWhiskerLeft (fieldCoordinateFourier k Ω m Λ ψ B o (jΩ)) (u)) ≪≫
    fieldCoordinateSquare_orientationNatIso k Ω m ψ B o (jΩ) jl sum unit

include jl sum unit in
/-- Inversion gives an equivalence on the whole bounded constructible category
over the extension field, including objects with no given arithmetic descent. -/
theorem fieldBoundedVectorFourier_isEquivalence : (G).IsEquivalence := by
  have : (H).IsEquivalence := fieldBoundedCoordinateFourier_isEquivalence k Ω m Λ ψ B o (jΩ) jl sum unit
  exact Functor.isEquivalence_of_iso (fieldBoundedVectorFourier_coordinateIso k Ω m Λ ψ B o j).symm

variable (ι : Coeff →+* ℂ) (χ : AddChar k ℂ) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E] (inc : characterCoefficientField ι χ ≤ E)
/-- On each positive integral precision the original nontrivial additive
character of an odd finite field induces the geometric Fourier equivalence. -/
theorem extensionIntegerGeometricFourier_isEquivalence (odd : ringChar k ≠ 2) (nt : χ ≠ 1) (n : ℕ) :
    (fieldBoundedVectorFourier k Ω m (extensionIntegerLevel E n)
      (extensionIntegerCharacter ι χ E inc n) B (fourierOriginLift k) j).IsEquivalence := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  exact fieldBoundedVectorFourier_isEquivalence k Ω m _ _ B _ j IsCofiltered.nonempty.some
    (extensionIntegerCharacter_sum ι χ E inc odd nt n) (extensionIntegerCardUnit ι χ E inc odd n)

end DimensionGrowth.Fourier
