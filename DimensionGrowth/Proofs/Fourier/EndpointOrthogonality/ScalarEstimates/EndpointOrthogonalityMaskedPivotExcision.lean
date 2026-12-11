/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedParameterIntegration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityPivotParameterMasks

/-! Ordered localization for the original affine phase with an arbitrary
open parameter mask imposed on every precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem regularPhase_integralHigherFixed {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
    [Algebra k A] (r : A) {B : Scheme.{0}} {f : Spec (.of A) ⟶ B} (C : TauCeti.Compactification f)
    (h : RegularPhaseFixed (k := k) r C) (m d : ℕ) (b : k) :
    universal k ℤ_[2] b • 𝟙 ((chartCompactHigherImage C (Integral k) d).obj
      ((fourierIntegralLevelDiagram (k := k) r).obj (op m))) = 𝟙 _ := by
  apply compactHigher_fixed_restrict (modPow k m) C (levelSheaf r (finiteEtale_fibre k A r).1 m) d
  rw [show modPow k m (universal k ℤ_[2] b) = universal k (ZMod (2^m)) b from change_universal k _ b]
  exact h m d b

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
    (O : (Spec (.of (chartRing D))).Opens) (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (curves : ProperBaseChangeOverAlgClosed.{0,0}) (odd : ringChar k ≠ 2)
local notation "Λ" => Integral k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "phaseAt" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "towerAt" A:arg => fourierIntegralLevelDiagram (k := k) (phaseAt A)
local notation "masked" => (towerAt D) ⋙ parameterOpenCut (freeChartProjection D f ⁻¹ᵁ O) (Λ)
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

include curves odd in
/-- Each term cut off the prescribed proper model by ordered localization
is fixed before specialization, with the full parameter mask in its coefficients. -/
theorem maskedUnitOpen_fixed (a d : ℕ) (s : k) :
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
    let cut := parameterOpenCut (unitProjection ⁻¹ᵁ (baseMap ⁻¹ᵁ O)) (Λ)
    let coord := pullbackFreeParameterCut (lower) (freeChartProjection D f) unitProjection baseMap
      (affineUnitParameterSquare D (slopes) i) O (Λ)
    let cover : G ≅ cut.obj (F.obj (op a)) :=
      coord.app ((towerAt D).obj (op a)) ≪≫ cut.mapIso (E.affineUnitStratumLevel h l D i a)
    apply fixedScalarUnderIso (L := Λ) (H.mapIso cover).symm
    let g := Spec.map (CommRingCat.ofHom ((chartMap unitChartAt).comp MvPolynomial.C))
    have : LocallyOfFiniteType g := chartParameter_locallyOfFiniteType unitChartAt
    obtain ⟨P⟩ := affineMorphism_hasCompactification g
    obtain ⟨V,reg⟩ := E.unitChart_freeSpaceRegular_action h l D odd i
    exact maskedParameterDeckFixed unitProjection g V P B F (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
      fourierIntegralLevelDiagram_annihilator (k := k) _ z.unop⟩) curves (baseMap ⁻¹ᵁ O)
      (universal k ℤ_[2]) (integral_card_isUnit odd)
      (fun z b u ↦ regularPhase_integralHigherFixed (phaseAt unitChartAt) V reg z.unop b u) (op a) d s

include curves odd in
/-- The open localization quotient on the original absolute model is an
isomorphism after taking the full masked tower and the nontrivial character. -/
@[no_expose] def maskedChart_characterExcision (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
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
    exact ConcreteCategory.congr_hom (E.maskedUnitOpen_fixed h l D O C curves odd j b.unop m s)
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
