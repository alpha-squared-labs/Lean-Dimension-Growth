/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleParameterFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedPivotExcision

/-! Original free-coordinate integration away from its common closed zero
locus, for the entire pulled-back constructible parameter selector. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections
set_option quotPrecheck false
def parameterTreeSquare {X Y A B : Scheme.{0}} (i : X ⟶ Y) (f : Y ⟶ B) (g : X ⟶ A)
    (j : A ⟶ B) (w : i ≫ f = g ≫ j) (T : OpenClosedCut B) (R : Type) [CommRing R] :
    (T.pull f).selector R ⋙ arithmeticPullback i (ModuleCat.{0} R) ≅
      arithmeticPullback i (ModuleCat.{0} R) ⋙ ((T.pull j).pull g).selector R := by
  have same : (T.pull f).pull i=(T.pull j).pull g := by rw [OpenClosedCut.pull_comp,w,OpenClosedCut.pull_comp]
  exact (T.pull f).selectorBaseChange i R ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun a ↦ a.selector R) same))
end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
    (O : OpenClosedCut (Spec (.of (chartRing D)))) (C : TauCeti.Compactification (affineChartStructuralMap D f))
     (odd : ringChar k ≠ 2)
local notation "Λ" => Integral k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "phaseAt" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "towerAt" A:arg => fourierIntegralLevelDiagram (k := k) (phaseAt A)
local notation "masked" => (towerAt D) ⋙ (O.pull (freeChartProjection D f)).selector (Λ)
local notation "opens" => (List.ofFn (slopes)).map (affinePivotOpen D f)
local notation "incMap" => affineIncidenceInclusion D (slopes)
variable (i : Fin f)
local notation "prior" => earlierSlopes (slopes) i
local notation "pref" => chartAppendEquations D (prior)
local notation "unitChartAt" => unitChart D (slopes) i
local notation "unitProjection" => freeChartProjection unitChartAt f
local notation "lower" => affineOpenPivot pref f ((slopes) i) ≫ affineClosedPivot D f prior
local notation "baseMap" => affineUnitParameterInclusion D (slopes) i
local notation "remaining" => orderedBoundaryDiagram (((prior).map (affinePivotOpen D f)).map (fun A ↦ C.j ''ᵁ A)) ((masked) ⋙ extensionByZero C.j (Λ))
local notation "nextOpen" => C.j ''ᵁ affinePivotOpen D f ((slopes) i)

include odd in
/-- Each term cut off the prescribed proper model by ordered localization
is fixed before specialization, with the full parameter mask in its coefficients. -/
theorem constructibleUnitOpen_fixed (a d : ℕ) (s : k) :
    universal k ℤ_[2] s • 𝟙 (moduleCohomology (openLocalization (nextOpen).ι ((remaining).obj (op a))).X₁ d) = 𝟙 _ := by
  let B := affineUnitCompactification D (slopes) i C
  let H := fourierCompactModuleFunctor B.j (Λ) d
  let G := (arithmeticPullback (lower) (ModuleCat.{0} (Λ))).obj ((masked).obj (op a))
  let e := (affineUnitCompactGroups D (slopes) i C (masked) d).app (op a)
  apply fixedScalarUnderIso (L := Λ) e.symm
  rcases subsingleton_or_nontrivial (chartRing unitChartAt) with tiny | nontriv
  · have empty : IsEmpty (affineFreeChart unitChartAt f) := inferInstanceAs (IsEmpty (PrimeSpectrum (Poly (chartRing unitChartAt) f)))
    have zero : IsZero G := geometricStalks_conservative.isZero_iff.mpr (fun x ↦ (empty.false x).elim)
    exact (H.map_isZero zero).eq_of_src _ _
  · let F := towerAt unitChartAt
    let cut := ((O.pull (baseMap)).pull (unitProjection)).selector (Λ)
    let coord := parameterTreeSquare (lower) (freeChartProjection D f) unitProjection baseMap
      (affineUnitParameterSquare D (slopes) i) O (Λ)
    let cover : G ≅ cut.obj (F.obj (op a)) :=
      coord.app ((towerAt D).obj (op a)) ≪≫ cut.mapIso (E.affineUnitStratumLevel h l D i a)
    apply fixedScalarUnderIso (L := Λ) (H.mapIso cover).symm
    let g := Spec.map (CommRingCat.ofHom ((chartMap unitChartAt).comp MvPolynomial.C))
    have : LocallyOfFiniteType g := chartParameter_locallyOfFiniteType unitChartAt
    obtain ⟨P⟩ := affineMorphism_hasCompactification g
    obtain ⟨V,reg⟩ := E.unitChart_freeSpaceRegular_action h l D odd i
    let F₁ := F ⋙ cut
    apply absoluteParameterDeckFixed unitProjection g V P B F₁
      (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,coefficientAnnihilator_map cut
        (fourierIntegralLevelDiagram_annihilator (k:=k) _ z.unop)⟩) properCurveBaseChange
      (universal k ℤ_[2]) (integral_card_isUnit odd) _ (op a) d s
    intro z b u
    exact parameterCut_compactHigher_fixed unitProjection V (O.pull (baseMap)) (Λ) (F.obj z) (2^z.unop)
      (pow_pos (by decide) _) (fourierIntegralLevelDiagram_annihilator (k:=k) _ z.unop) b _
      (regularPhase_integralHigherFixed (phaseAt unitChartAt) V reg z.unop b u)

include odd in
/-- The open localization quotient on the original absolute model is an
isomorphism after taking the full masked tower and the nontrivial character. -/
@[no_expose] def constructibleChart_characterExcision (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((masked) ⋙ fourierCompactModuleFunctor C.j (Λ) d)) ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (((masked) ⋙ arithmeticPullback incMap (ModuleCat.{0} (Λ))) ⋙
        fourierCompactModuleFunctor (incMap ≫ C.j).toImage (Λ) d)) := by
  have fixed : orderedOpenFixed d ((opens).map (fun P ↦ C.j ''ᵁ P)) ((masked) ⋙ extensionByZero C.j (Λ)) := by
    rw [List.map_map]
    apply orderedFixedOfPrefixes
    intro before p after eq b s m _
    obtain ⟨j,hj,ha⟩ := ofFn_pivotPrefix (slopes) before p after eq
    subst p
    subst before
    rw [← List.map_map]
    exact ConcreteCategory.congr_hom (E.constructibleUnitOpen_fixed h l D O C odd j b.unop m s)
  have locus (x : affineFreeChart D f) : x ∈ Set.range incMap ↔ ∀ P ∈ (opens), x ∉ P := by
    rw [affineIncidence_locus]
    constructor
    · intro all P mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      exact all j
    · intro all j
      exact all _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩)
  exact schematicPivotExcision incMap C.j (opens) locus (masked) d fixed ι ψ nt

end DimensionGrowth.Endpoint
