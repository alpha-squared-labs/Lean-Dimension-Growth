/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCharacterExcision
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteFrobeniusCoordinates

/-! Cancellation for all powers of the canonical Stacks Frobenius on an
open, extended by zero inside a finite-field scheme, after projection to
the character of the original dyadic group-ring tower. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k

abbrev stacksComplexCharacterLimit := stacksCharacterLimit ι ψ ⋙ ModuleCat.extendScalars.{0,0,1} ι

theorem stacksComplexCharacterLimit_exact {A B C : ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)}
    (a : A ⟶ B) (b : B ⟶ C) (ex : ∀ n, Function.Exact (a.app n) (b.app n)) (fin : ∀ n, Finite (A.obj n)) :
    Function.Exact ((stacksComplexCharacterLimit ι ψ).map a) ((stacksComplexCharacterLimit ι ψ).map b) := by
  let := ι.toAlgebra
  exact Module.Flat.lTensor_exact ℂ (stacksCharacterLimit_exact ι ψ a b ex fin)

variable {K Ω : Type} [Field K] [Fintype K] [Field Ω] [Algebra K Ω] {X Z U : Scheme.{0}}
  (f : X ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP K p]
  (card : Fintype.card K=p^q) (z : Z ⟶ X) [IsClosedImmersion z] (u : U ⟶ X) [IsOpenImmersion u]
  (complement : Set.range u.base = (Set.range z.base)ᶜ) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X)
local notation "O" => etaleModuleOpenPart (Λ) u
local notation "C" => etaleModuleClosedPart (Λ) z
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "φ" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "ε" => (etaleModuleExtensionByZeroAdj.{0,0} (Λ) u).counit
local notation "η" => (etaleModuleInverseImageAdj.{0,0} (Λ) z).unit
local notation "P" i:arg => (D ⋙ (O)) ⋙ (H i)
local notation "A" i:arg => D ⋙ (H i)
local notation "B" i:arg => (D ⋙ (C)) ⋙ (H i)
local notation "sp" => stacksComplexCharacterLimit ι ψ
local notation "π₁" i:arg => Functor.whiskerLeft (D ⋙ (O)) (φ i)
local notation "π₂" i:arg => Functor.whiskerLeft D (φ i)
local notation "π₃" i:arg => Functor.whiskerLeft (D ⋙ (C)) (φ i)
local notation "δ" i:arg d:arg h:arg => stacksOpenBoundary (Ω:=Ω) f J p q card z u complement D i d h

private abbrev inclusion (i : ℤ) : (P i) ⟶ (A i) := Functor.whiskerLeft D (Functor.whiskerRight (ε) (H i))

private abbrev quotient (i : ℤ) : (A i) ⟶ (B i) := Functor.whiskerLeft D (Functor.whiskerRight (η) (H i))

local notation "a" i:arg => inclusion (Ω:=Ω) f J u D i
local notation "b" i:arg => quotient (Ω:=Ω) f J z D i

variable (finU : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite ((((D ⋙ etaleModuleOpenPart (Integral k) u) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k))) (finX : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite (((D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  (finZ : ∀ (i : ℤ) (n : ℕᵒᵖ), Finite ((((D ⋙ etaleModuleClosedPart (Integral k) z) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i).obj n) : ModuleCat.{1} (Integral k)))
  [∀ i : ℤ, Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((D ⋙ etaleModuleOpenPart (Integral k) u) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]
  [∀ i : ℤ, Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj (D ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]
  [∀ i : ℤ, Module.Finite ℂ ((stacksComplexCharacterLimit ι ψ).obj ((D ⋙ etaleModuleClosedPart (Integral k) z) ⋙ compactSupportSheafCohomology (Integral k) f J Ω i))]

def stacksSignedBoundaryMap (i d : ℤ) (h : i+1=d) :=
  FrobeniusModule.finiteCoordinateMap ((sp).map (δ i d h))
    (((sp).map_comp _ _).symm.trans (((sp).congr_map
      (stacksOpenBoundary_commute (Ω:=Ω) f J p q card z u complement D i d h)).trans ((sp).map_comp _ _)))

local notation "bd" i:arg d:arg h:arg => stacksSignedBoundaryMap ι ψ (Ω:=Ω) f J p q card z u complement D i d h
local notation "openRoots" i:arg => ((sp).map (π₁ i)).hom.charpoly.roots
local notation "wholeRoots" i:arg => ((sp).map (π₂ i)).hom.charpoly.roots
local notation "closedRoots" i:arg => ((sp).map (π₃ i)).hom.charpoly.roots

include finU finX finZ in
theorem stacksSignedLocalization_spectra (i d d' : ℤ) (h : i+1=d) (h' : d+1=d') :
    (openRoots d) + (closedRoots d) = (wholeRoots d) + (bd i d h).imageSpectrum + (bd d d' h').imageSpectrum := by
  have ca : (π₁ d) ≫ (a d) = (a d) ≫ (π₂ d) :=
    NatTrans.ext (funext fun n ↦ ((φ d).naturality ((ε).app (D.obj n))).symm)
  have cb : (π₂ d) ≫ (b d) = (b d) ≫ (π₃ d) :=
    NatTrans.ext (funext fun n ↦ ((φ d).naturality ((η).app (D.obj n))).symm)
  let m := FrobeniusModule.finiteCoordinateMap ((sp).map (a d)) (((sp).map_comp _ _).symm.trans (((sp).congr_map ca).trans ((sp).map_comp _ _)))
  let l := FrobeniusModule.finiteCoordinateMap ((sp).map (b d)) (((sp).map_comp _ _).symm.trans (((sp).congr_map cb).trans ((sp).map_comp _ _)))
  rw [← FrobeniusModule.ofFiniteCoordinates_spectrum ((sp).map (π₁ d)),← FrobeniusModule.ofFiniteCoordinates_spectrum ((sp).map (π₂ d)),
    ← FrobeniusModule.ofFiniteCoordinates_spectrum ((sp).map (π₃ d))]
  apply FrobeniusModule.localization_spectra (bd i d h) m l (bd d d' h')
  · apply FrobeniusModule.finiteCoordinateMap_exact
    let := ι.toAlgebra
    exact Module.Flat.lTensor_exact ℂ (stacksOpenBoundary_exact ι ψ (Ω:=Ω) f J p q card z u complement D i d h (finZ i))
  · apply FrobeniusModule.finiteCoordinateMap_exact
    apply stacksComplexCharacterLimit_exact ι ψ _ _ _ (finU d)
    intro n
    exact exact_compactSupportSheafCohomology_openClosed (Λ) f J Ω z u complement (D.obj n) d
  · apply FrobeniusModule.finiteCoordinateMap_exact
    apply stacksComplexCharacterLimit_exact ι ψ _ _ _ (finX d)
    intro n
    exact exact_compactSupportSheafδ (Λ) f J Ω p q card
      (shortExact_etaleModuleExtensionByZero_directImage (Λ) z u complement (D.obj n)).choose_spec d d' h'

def stacksSignedBoundarySpectrum : ℕ → Multiset ℂ
  | 0 => (bd (-1) 0 (by decide)).imageSpectrum
  | i+1 => (bd (i : ℤ) (↑(i+1) : ℤ) (by omega)).imageSpectrum

local notation "Bnd" => stacksSignedBoundarySpectrum ι ψ (Ω:=Ω) f J p q card z u complement D

include finU finX finZ in
def stacksSignedLocalizationCancellation (N : ℕ) (first : (Bnd) 0 = 0) (last : (Bnd) N = 0) :
    FrobeniusCancellation N (fun i ↦ (openRoots (i : ℤ)) + (closedRoots (i : ℤ))) (fun i ↦ (wholeRoots (i : ℤ))) where
  boundary := Bnd
  balance i := by
    cases i with
    | zero => exact stacksSignedLocalization_spectra ι ψ (Ω:=Ω) f J p q card z u complement D finU finX finZ (-1) 0 1 (by decide) (by decide)
    | succ i => exact stacksSignedLocalization_spectra ι ψ (Ω:=Ω) f J p q card z u complement D finU finX finZ i (↑(i+1) : ℤ) (↑(i+2) : ℤ) (by omega) (by omega)
  first := first
  last := last

include finU finX finZ in
/-- At every extension degree the power traces on the open are the
arithmetic ambient traces less the traces of the closed complement. -/
theorem stacksSignedOpen_powerTrace (N e : ℕ) (first : (Bnd) 0 = 0) (last : (Bnd) N = 0) :
    (∑ i ∈ Finset.range N, (-1 : ℂ)^i * (((openRoots (i : ℤ)).map (·^e)).sum)) =
      (∑ i ∈ Finset.range N, (-1 : ℂ)^i * (((wholeRoots (i : ℤ)).map (·^e)).sum)) -
      ∑ i ∈ Finset.range N, (-1 : ℂ)^i * (((closedRoots (i : ℤ)).map (·^e)).sum) :=
  (stacksSignedLocalizationCancellation ι ψ (Ω:=Ω) f J p q card z u complement D finU finX finZ N first last).open_alternating_powers e

end DimensionGrowth.Deligne
