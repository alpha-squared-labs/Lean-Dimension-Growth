/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneAdicLocalizationSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneLocalizationTowerTriangle
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower

/-! Open excision on the proper direct image of the genuine
Artin–Schreier/Kummer coefficient system over a finite field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {k K Ω A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Field Ω]
  [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsAlgebraic K Ω] [CommRing A] [Nontrivial A] [Algebra k A]
  (r u : A) (et : Algebra.Etale A (KummerSign.Cover u)) {X Y : Scheme.{0}}
  (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y) (O : X.Opens)
local notation "Λ" => Integral k
local notation "Sh" => Sheaf Y.smallEtaleTopology (ModuleCat.{0} (Λ))

/-- The signed tower is first extended by zero to its compactification. The
cut on that compactification is then pushed to the parameter scheme. -/
abbrev signedLocalizationTower :=
  signedTower (k:=k) r u et ⋙ extensionByZero j (Λ) ⋙ localizationTriangleFunctor O f (Λ)

variable (c : Spec (.of K) ⟶ Y) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "T" => signedLocalizationTower (k:=k) r u et j f O
local notation "G" => characterTowerRealization (Ω:=Ω) c ι ψ
local notation "φ" => characterTowerFrobenius (Ω:=Ω) c ι ψ
local notation "P" => rationalGeometricPoint (Ω:=Ω) c
variable (i₀ i i₁ : ℤ) (prev : i₀+1=i) (next : i+1=i₁)
  [∀ n, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj ((triangleTowerClosed (signedLocalizationTower (k:=k) r u et j f O) i₀).obj n) : ModuleCat (Integral k))]
  [∀ n, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj ((triangleTowerOpen (signedLocalizationTower (k:=k) r u et j f O) i).obj n) : ModuleCat (Integral k))]
  [∀ n, Finite ((rationalGeometricPoint (Ω:=Ω) c).sheafFiber.obj ((triangleTowerWhole (signedLocalizationTower (k:=k) r u et j f O) i).obj n) : ModuleCat (Integral k))]
  [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj (triangleTowerClosed (signedLocalizationTower (k:=k) r u et j f O) i₀))] [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj (triangleTowerOpen (signedLocalizationTower (k:=k) r u et j f O) i))]
  [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj (triangleTowerWhole (signedLocalizationTower (k:=k) r u et j f O) i))] [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj (triangleTowerClosed (signedLocalizationTower (k:=k) r u et j f O) i))]
  [Module.Finite ℂ ((characterTowerRealization (Ω:=Ω) c ι ψ).obj (triangleTowerOpen (signedLocalizationTower (k:=k) r u et j f O) i₁))]

/-- The signed character sheaf's actual open and closed Frobenius roots in
degree `i`, with both adjacent connecting images retained with multiplicity. -/
theorem signedTowerLocalization_spectra :
    (realizedFrobenius (G) (φ) (triangleTowerOpen (T) i)).spectrum +
      (realizedFrobenius (G) (φ) (triangleTowerClosed (T) i)).spectrum =
    (realizedFrobenius (G) (φ) (triangleTowerWhole (T) i)).spectrum +
      (realizedFrobeniusMap (G) (φ) (triangleTowerBoundary (T) i₀ i prev)).imageSpectrum +
      (realizedFrobeniusMap (G) (φ) (triangleTowerBoundary (T) i i₁ next)).imageSpectrum :=
  adicLocalization_spectra c ι ψ (T) i₀ i i₁ prev next
    (fun n ↦ localizationTriangleFunctor_distinguished O f (Λ) ((extensionByZero j (Λ)).obj ((signedTower (k:=k) r u et).obj n)))

end DimensionGrowth.Deligne
