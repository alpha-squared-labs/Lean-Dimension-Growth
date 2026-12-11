/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCurveCharacter

/-! Uniform top-degree vanishing on the full affine Fourier component,
on its affine curve models in the function field, and on degree-two covers. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n}
local notation "K" => Alg k
local notation "coord" => fourierComponentRing C
local notation "q" => Ideal.Quotient.mk (vanishingIdeal K C)

/-- A dense chart in an affine curve model inside the component field
(or a quadratic extension) computes the compact groups of the whole model. -/
theorem fourierAffineCurve_of_genericPhase_over {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (odd : ringChar k ≠ 2) {E : Type} [Field E] (phase : E)
    (integral : ∀ (A : Type) [CommRing A] [IsDomain A] (l : A →+* E), Function.Injective l →
      ∀ t : A, l t = phase → IsDomain (Cover k t))
    {V : Type} [CommRing V] [IsDomain V] [Algebra Ω V] [Algebra.FiniteType Ω V]
    [Algebra k V] [IsScalarTower k Ω V] (dim : ringKrullDim V = 1)
    (i : V →+* E) (inj : Function.Injective i) (r : V) (value : i r = phase)
    (M : TauCeti.Compactification (Spec.algebraMap Ω V)) :
    FourierCurveTopGroups (k := k) r M.j := by
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨a,na,D,nD,π,fin,et,base,small⟩ := CurveInterpolation.exists_finite_etale_specAway Ω V dim
  let A := Localization.Away a
  let φ := algebraMap V A
  have : IsDomain A := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors na)
  have unit : IsUnit (i a) := isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using inj.ne na)
  let l : A →+* E := IsLocalization.Away.lift a unit
  have comp : l.comp φ = i := IsLocalization.Away.lift_comp a unit
  have faithful : Function.Injective l := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers a) l).mpr
    intro x y
    change φ x = φ y ↔ (l.comp φ) x = (l.comp φ) y
    rw [comp,inj.eq_iff]
    exact (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors na)).eq_iff
  have : IsDomain (Cover k (φ r)) := integral A l faithful _ (by
    change (l.comp φ) r = _
    rwa [comp])
  let u := Spec.map (CommRingCat.ofHom φ)
  have : Finite {x : Spec (.of V) // x ∉ Set.range u} := by
    have range : Set.range u = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum V)) :=
      PrimeSpectrum.localization_away_comap_range _ _
    change Finite ↥(Set.range u)ᶜ
    rw [range,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,compl_compl]
    exact small.to_subtype
  have : IsFinite π := fin
  have : Etale π := et
  have over : π ≫ parameterStructure D = (u ≫ M.j) ≫ M.p := by
    rw [Category.assoc,M.obj.ι_π]
    have lhs : parameterStructure D = Spec.algebraMap Ω (Localization.Away D) := by
      rw [parameterStructure,parameterInclusion,← Spec.map_comp]
      apply congrArg Spec.map
      ext x
      exact (IsScalarTower.algebraMap_apply Ω (Polynomial Ω) (Localization.Away D) x).symm
    rw [lhs,base,← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact IsScalarTower.algebraMap_apply Ω V A x
  exact fourierAffineCurve_topGroups_of_chart r M.j φ (fun x ↦ (IsScalarTower.algebraMap_apply k V A x).symm)
    D π M.p over nD odd

/- The original geometric fibre is over the chosen algebraic closure. -/
theorem fourierAffineCurve_of_genericPhase
    (odd : ringChar k ≠ 2) {E : Type} [Field E] (phase : E)
    (integral : ∀ (A : Type) [CommRing A] [IsDomain A] (l : A →+* E), Function.Injective l →
      ∀ t : A, l t = phase → IsDomain (Cover k t))
    {V : Type} [CommRing V] [IsDomain V] [Algebra K V] [Algebra.FiniteType K V]
    [Algebra k V] [IsScalarTower k K V] (dim : ringKrullDim V = 1)
    (i : V →+* E) (inj : Function.Injective i) (r : V) (value : i r = phase)
    (M : TauCeti.Compactification (Spec.algebraMap K V)) :
    FourierCurveTopGroups (k := k) r M.j :=
  fourierAffineCurve_of_genericPhase_over odd phase integral dim i inj r value M

theorem FourierComponentIntegralCover.affineCurve
    (cover : FourierComponentIntegralCover C P) (odd : ringChar k ≠ 2)
    {F E : Type} [Field F] [Algebra K F] [Algebra coord F] [IsScalarTower K coord F] [IsFractionRing coord F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (deg : Module.finrank F E ≤ 2)
    {V : Type} [CommRing V] [IsDomain V] [Algebra K V] [Algebra.FiniteType K V]
    [Algebra k V] [IsScalarTower k K V] (dim : ringKrullDim V = 1)
    (i : V →+* E) (inj : Function.Injective i) (r : V)
    (phase : i r = algebraMap F E (algebraMap coord F (q P))) (M : TauCeti.Compactification (Spec.algebraMap K V)) :
    FourierCurveTopGroups (k := k) r M.j :=
  fourierAffineCurve_of_genericPhase odd _ (cover F E deg) dim i inj r phase M

/-- Actual cohomology on the closed affine component with the original phase
and any proper compactification, uniformly outside the original level exceptions. -/
theorem fourier_uniformOriginalCurveComponent (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w,
        affineDim (T.domain z) = 1 → w ∉ T.levelExceptions 1 z →
        ∀ C, (top : topComponent (T.domain z) C 1) →
          letI : (vanishingIdeal (Alg k) C).IsPrime := top.2.1
          let B := fourierComponentRing C
          letI : IsDomain B := Ideal.Quotient.isDomain _
          let r := Ideal.Quotient.mk (vanishingIdeal (Alg k) C) (T.phasePolynomial z w)
          ∀ M : TauCeti.Compactification (Spec.algebraMap (Alg k) B),
            FourierCurveTopGroups (k := k) r M.j := by
  obtain ⟨s,all⟩ := fourier_uniformComponentIntegralCover b
  refine ⟨max 2 s,?_⟩
  intro k _ _ hi p n m T size z w dim out C top B r M
  have : (vanishingIdeal (Alg k) C).IsPrime := top.2.1
  have : IsDomain B := Ideal.Quotient.isDomain _
  have ringDim : ringKrullDim B = 1 := by simpa [B,fourierComponentRing,affineDim] using top.2.2.1
  let F := FractionRing B
  have integral := all k ((le_max_right ..).trans_lt hi) p n m T size z w 1 zero_lt_one
    (by simpa using dim) out C top
  exact integral.affineCurve (ne_of_gt ((le_max_left ..).trans_lt hi)) (F := F) (E := F)
    (by simp) ringDim (algebraMap B F) (IsFractionRing.injective B F) r (by simp [r,B]) M

end DimensionGrowth
