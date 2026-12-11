/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.DeligneFrobeniusCancellation
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactDegreeOneLocalization
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Spectral multiplicities on a distinguished triangle, including the
arithmetic open-closed localization triangle after derived pushforward. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
namespace DimensionGrowth.Deligne
open FrobeniusModule
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

section Triangle
variable {C : Type*} [Category* C] [Abelian C]
  (G : C ⥤ ModuleCat.{0} ℂ) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (φ : G ⟶ G)

def realizedFrobenius (M : C) [Module.Finite ℂ (G.obj M)] : FrobeniusModule :=
  ⟨G.obj M,inferInstance,(φ.app M).hom⟩

def realizedFrobeniusMap {M N : C} [Module.Finite ℂ (G.obj M)] [Module.Finite ℂ (G.obj N)]
    (f : M ⟶ N) : (realizedFrobenius G φ M).Map (realizedFrobenius G φ N) :=
  ⟨(G.map f).hom,fun x ↦ (ConcreteCategory.congr_hom (φ.naturality f) x).symm⟩

variable (D : Triangle (DerivedCategory C)) (dist : D ∈ distTriang _) (i₀ i i₁ : ℤ)
  (prev : i₀+1=i) (next : i+1=i₁)
variable [Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C i₀).obj D.obj₃))] [Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C i).obj D.obj₁))]
  [Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C i).obj D.obj₂))] [Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C i).obj D.obj₃))]
  [Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C i₁).obj D.obj₁))]

include dist in
/-- The Frobenius-equivariant images that cancel in adjacent degrees are the
actual connecting maps of the triangle, transported through the exact realization. -/
theorem triangle_frobenius_spectra :
    (realizedFrobenius G φ ((DerivedCategory.homologyFunctor C i).obj D.obj₁)).spectrum +
      (realizedFrobenius G φ ((DerivedCategory.homologyFunctor C i).obj D.obj₃)).spectrum =
    (realizedFrobenius G φ ((DerivedCategory.homologyFunctor C i).obj D.obj₂)).spectrum +
      (realizedFrobeniusMap G φ (DerivedCategory.HomologySequence.δ D i₀ i prev)).imageSpectrum +
      (realizedFrobeniusMap G φ (DerivedCategory.HomologySequence.δ D i i₁ next)).imageSpectrum := by
  apply FrobeniusModule.localization_spectra _ (realizedFrobeniusMap G φ ((DerivedCategory.homologyFunctor C i).map D.mor₁))
    (realizedFrobeniusMap G φ ((DerivedCategory.homologyFunctor C i).map D.mor₂)) _
  · exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((DerivedCategory.HomologySequence.exact₁ D dist i₀ i prev).map G)
  · exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((DerivedCategory.HomologySequence.exact₂ D dist i).map G)
  · exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((DerivedCategory.HomologySequence.exact₃ D dist i i₁ next).map G)

end Triangle

section BoundedTriangle
variable {C : Type*} [Category* C] [Abelian C]
  (G : C ⥤ ModuleCat.{0} ℂ) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (φ : G ⟶ G) (D : Triangle (DerivedCategory C)) (N : ℕ)
  [∀ a : ℤ, Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C a).obj D.obj₁))]
  [∀ a : ℤ, Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C a).obj D.obj₂))]
  [∀ a : ℤ, Module.Finite ℂ (G.obj ((DerivedCategory.homologyFunctor C a).obj D.obj₃))]

/-- The incoming connecting image in degree `i`, including the boundary
from degree `-1` when `i = 0`. -/
def triangleBoundarySpectrum : ℕ → Multiset ℂ
  | 0 => (realizedFrobeniusMap G φ (DerivedCategory.HomologySequence.δ D (-1) 0 (by decide))).imageSpectrum
  | i+1 => (realizedFrobeniusMap G φ (DerivedCategory.HomologySequence.δ D (i : ℤ) (↑(i+1) : ℤ) (by omega))).imageSpectrum

/-- With vanishing connecting images at the two truncation endpoints, the
entire distinguished triangle gives one cancellation for all Frobenius powers. -/
def triangleFrobeniusCancellation (dist : D ∈ distTriang _)
    (first : triangleBoundarySpectrum G φ D 0 = 0) (last : triangleBoundarySpectrum G φ D N = 0) :
    FrobeniusCancellation N
      (fun i ↦ (realizedFrobenius G φ ((DerivedCategory.homologyFunctor C i).obj D.obj₁)).spectrum +
        (realizedFrobenius G φ ((DerivedCategory.homologyFunctor C i).obj D.obj₃)).spectrum)
      (fun i ↦ (realizedFrobenius G φ ((DerivedCategory.homologyFunctor C i).obj D.obj₂)).spectrum) where
  boundary := triangleBoundarySpectrum G φ D
  balance i := by
    cases i with
    | zero => exact triangle_frobenius_spectra G φ D dist (-1) 0 1 (by decide) (by decide)
    | succ i => exact triangle_frobenius_spectra G φ D dist i (↑(i+1) : ℤ) (↑(i+2) : ℤ) (by omega) (by omega)
  first := first
  last := last

end BoundedTriangle

open EndpointOrthogonality EtaleCompactSections EtaleBaseChange
variable {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y) {E : Type} [Field E]
local notation "Sh" S:arg => Sheaf (Scheme.smallEtaleTopology S) (ModuleCat.{0} E)

/-- The localization triangle on the target, formed from the actual open
immersion and sheaf before evaluating Frobenius. -/
def directImageLocalizationTriangle (M : Sh X) : Triangle (DerivedCategory (Sh Y)) :=
  ((push f E).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj
    (boundedLocalizationTriangle (openLocalization_shortExact j M))

theorem directImageLocalizationTriangle_distinguished (M : Sh X) :
    directImageLocalizationTriangle j f M ∈ distTriang _ :=
  ((push f E).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (boundedLocalizationTriangle_distinguished (openLocalization_shortExact j M))

end DimensionGrowth.Deligne
