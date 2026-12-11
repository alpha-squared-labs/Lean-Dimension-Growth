/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedResidualCover
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDerivedConcentration

/-! The compact higher direct images of the original incidence phase
with all its free coordinates, compared on the parameter scheme and
at all its geometric points with untwisted compact images. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] {n f t : ℕ}
  (E : Endpoint k n f t) (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "B" => Spec (.of (chartRing (Z)))
local notation "X" => Spec (.of (Poly (chartRing (Z)) f))
local notation "π" => freeChartProjection (Z) f
local notation "M" => ModuleCat.{0} Λ
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "et" => (finiteEtale_fibre k _ (r)).1
local notation "C" => (constantSheaf (X).smallEtaleTopology M).obj (ModuleCat.of Λ Λ)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
  (ψ : AddChar k Λ) (T : TauCeti.Compactification (freeChartProjection (incidenceChart D
    (E.freeCoefficientPolynomial h l)) f))
local notation "H" d:arg => chartCompactHigherImage T Λ d
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ

/-- The compact higher image of the given original phase vanishes in exactly
the degrees where the constant coefficients vanish on the same compactification. -/
theorem incidenceResidual_higher_zero_iff (d : ℕ) :
    IsZero ((H d).obj (F)) ↔ IsZero ((H d).obj (C)) :=
  (Iso.isZero_iff ((H d).mapIso (E.incidenceChart_characterPullback h l D ψ).symm)).trans
    (residualCover_compactHigher_zero_iff (r) (et) ψ T d)

/-- For all geometric parameters, including nonclosed ones, each actual
compact higher direct image has the same stalk module as its constant
counterpart. -/
theorem incidenceResidual_higher_stalk (d : ℕ) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ B) :
    Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj ((H d).obj (F)) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj ((H d).obj (C))) := by
  obtain ⟨e⟩ := residualCover_compactHigher_stalk (r) (et) ψ T d s
  exact ⟨(Scheme.pointSmallEtale s).sheafFiber.mapIso
    ((H d).mapIso (E.incidenceChart_characterPullback h l D ψ).symm) ≪≫ e⟩

/-- Concentration of the constant compact images in degree twice the
number of free coordinates suffices for concentration of the original
bounded derived object in that degree, with its actual top sheaf. -/
@[no_expose] def incidenceResidual_derivedSingle
    (off : ∀ d : ℕ, d ≠ 2*f → IsZero ((H d).obj (C))) :
    (chartCompactImage T Λ).obj (F) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology M) (2*f : ℕ)).obj ((H (2*f)).obj (F)) :=
  boundedRightDerived_single (EtaleBaseChange.push T.p Λ) _ (2*f) (Iso.refl _)
    (fun d hd ↦ (E.incidenceResidual_higher_zero_iff h l D ψ T d).mpr (off d hd))

end DimensionGrowth.Endpoint
