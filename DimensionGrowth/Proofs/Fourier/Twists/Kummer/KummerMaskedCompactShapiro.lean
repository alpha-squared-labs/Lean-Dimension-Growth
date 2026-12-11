/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteImageSelector
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCompactModule
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseCompactExcision
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerTopSupport

/-! Compact Shapiro with the given constructible cut on the square-root
unit chart, including all maps in the integral coefficient diagram. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open scoped ZeroObject
open EtaleCompactSections EtaleBaseChange EtaleLinearHom Deligne KummerSign
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y C W : Scheme.{0}} {π : Y ⟶ X} [IsFinite π]
  {j : X ⟶ C} [IsOpenImmersion j] {v : Y ⟶ W} [IsOpenImmersion v]
  {g : W ⟶ C} [IsFinite g] (sq : IsPullback π v j g) (R : Type) [CommRing R]

/-- The finite map on the compactification may ramify along the boundary. -/
def finiteMaskedCompactShapiro (T : OpenClosedCut X) (i : ℕ) :
    (push π R ⋙ T.selector R) ⋙ fourierCompactModuleFunctor j R i ≅
      (T.pull π).selector R ⋙ fourierCompactModuleFunctor v R i := by
  let H := fourierModuleCohomologyFunctor C R i
  let cut := (T.pull π).selector R
  let e := T.selectorFiniteImage π R
  let cmp : (push π R) ⋙ fourierCompactModuleFunctor j R i ≅ fourierCompactModuleFunctor v R i :=
    Functor.isoWhiskerRight (properDirectImageExtensionByZero (R := R) sq) H ≪≫
      Functor.isoWhiskerLeft (extensionByZero v R) (EndpointOrthogonality.finiteImageModuleCohomology g R i)
  exact Functor.isoWhiskerRight e.symm _ ≪≫ Functor.isoWhiskerLeft cut cmp

namespace ConstructiblePhaseModel
variable {k : Type} [Field k] [Fintype k] {n b : ℕ}
  {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k} (U : ConstructiblePhaseModel (k := k) S u)
  (cx : complexity S b) (odd : ringChar k ≠ 2) (nz : ∀ x ∈ S, u x ≠ 0)
local notation "A" => U.unitChart
local notation "λ₀" => Spec.algebraMap (fourierComponentRing S) (A)
local notation "w" => algebraMap (fourierComponentRing S) (A) U.phase
local notation "π₀" => Spec.algebraMap (A) (Cover (w))
local notation "Λ" => Integral k

omit [Fintype k] in
include cx nz in
/-- One finite compactification of the actual quadratic cover computes
compact Shapiro for every upstairs diagram, degree and character. -/
theorem unitChart_maskedCompactShapiro :
    ∃ (W : Scheme.{0}) (v : Spec (.of (Cover (w))) ⟶ W) (g : W ⟶ (U.unitCompactification odd).Xbar)
      (_ : IsOpenImmersion v) (_ : IsFinite g), IsPullback (π₀) v (U.unitCompactification odd).j g ∧
      ∀ i, Nonempty (((push (π₀) (Λ) ⋙ U.unitChartCut) ⋙ fourierCompactModuleFunctor
        (U.unitCompactification odd).j (Λ) i) ≅
        ((chartSupportCut S (λ₀)).pull (π₀)).selector (Λ) ⋙ fourierCompactModuleFunctor v (Λ) i) := by
  obtain ⟨W,v,g,ov,fg,sq⟩ := U.unitCompactification_finiteCover odd
  let := U.unitChart_nontrivial nz
  have two : IsUnit (2:A) := by
    have h : (2 : Alg k) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
    simpa only [map_ofNat] using h.isUnit.map (algebraMap (Alg k) (A))
  let basis := (cover_finiteEtale (w) (IsLocalization.Away.algebraMap_isUnit U.phase) two).2.some
  let : Module.Finite (A) (Cover (w)) := Module.Finite.of_basis basis
  have : IsFinite (π₀) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨W,v,g,ov,fg,sq,fun i ↦ ⟨?_⟩⟩
  change (push (π₀) (Λ) ⋙ U.phaseChartSelector (R := Λ) (λ₀)) ⋙ _ ≅ _
  rw [U.phaseChartSelector_eq (λ₀) cx]
  exact finiteMaskedCompactShapiro sq (Λ) (chartSupportCut S (λ₀)) i
end ConstructiblePhaseModel

namespace Twists
variable {k : Type} [Field k] [Fintype k] {p n m b : ℕ}
  (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
  (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)

/-- The ordinary compact module on the quadratic cover has finite dimension before the comparison
with the permutation module. -/
theorem ordinaryPolynomialCompactModule_finite :
    Module.Finite Coeff (T.ordinaryPolynomialCompactModule size z w odd ι ψ i) := by
  let S := T.domain z
  let P := T.phasePolynomial z w
  let cx := Exists.intro b (T.baseFibre_complexity size z)
  classical
  change Module.Finite Coeff (geometricPolynomialCompactModule S P cx odd ι ψ i)
  by_cases pt : S.Nonempty
  · let M := polynomialConstructibleModel S P cx pt
    let : Module.Finite Coeff (M.compactModule odd ι ψ i) := M.compactModule_finite odd ι ψ i
    exact Module.Finite.equiv (geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ i).some.symm.toLinearEquiv
  · rw [geometricPolynomialCompactModule,dite_eq_right pt]
    have : Subsingleton ↑(0 : ModuleCat.{0} Coeff) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    infer_instance

end Twists
end DimensionGrowth
