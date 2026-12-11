/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedBoundary
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLine
public import Mathlib.Algebra.Polynomial.Bivariate

/-! The two standard affine charts of the projective line over k[s].
At binary precision the open direct image from the affine plane vanishes above degree two. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "D" => Localization.Away (Polynomial.X : A)
local notation "L" => RatFunc k
local notation "η" => Spec.algebraMap A L
local notation "j₀" => Spec.algebraMap A D
local notation "φ" => Polynomial.mapRingHom (Polynomial.C : k →+* A)
local notation "π" => Spec.map (CommRingCat.ofHom (φ))
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* B))
local notation "j" => pullback.snd (j₀) (π)
local notation "𝕃" => LaurentPolynomial A
local notation "u" => projectiveLinePuncturedChart A
local notation "xC" => projectiveLineXChart A
local notation "yC" => projectiveLineYChart A

/-- Exchanging the two polynomial coordinates identifies the transverse projection with the standard projection. -/
def fourierReciprocalChart_swap : Spec (.of (Polynomial (Polynomial k))) ≅ Spec (.of (Polynomial (Polynomial k))) :=
  Scheme.Spec.mapIso (Bivariate.swap (R := k)).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem fourierReciprocalChart_swap_projection : (fourierReciprocalChart_swap k).hom ≫ (π₁) = (π) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦ Bivariate.swap_C x)

theorem fourierReciprocalChart_finiteType : LocallyOfFiniteType (π) := by
  rw [← fourierReciprocalChart_swap_projection k]
  have : LocallyOfFiniteType (π₁) := inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A B))))
  infer_instance

theorem fourierReciprocalChart_genericDimension : topologicalKrullDim (pullback (η) (π) : Scheme.{0}) ≤ 1 := by
  let e := fourierReciprocalChart_swap k
  let m := pullback.map (η) (π) (η) (π₁) (𝟙 _) e.hom (𝟙 _) (by simp)
    (by simpa [e] using (fourierReciprocalChart_swap_projection k).symm)
  have : IsIso m := by dsimp [m]; infer_instance
  let i := asIso m ≪≫ pullbackSymmetry (η) (π₁) ≪≫ fourierPolynomialProjection_fibreIso (η)
  rw [(Scheme.homeoOfIso i).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (Polynomial L)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- The open part of the reciprocal chart is the base change from the punctured parameter line. -/
theorem fourierReciprocalChart_localization : ∃ b : Spec (.of (LaurentPolynomial A)) ⟶ Spec (.of (D)), IsPullback b (u) (j₀) (π) := by
  have : IsLocalization.Away ((φ) X) 𝕃 := by
    change IsLocalization.Away (Polynomial.map C (X : A)) 𝕃
    rw [map_X]
    infer_instance
  let b := IsLocalization.Away.map D 𝕃 (φ) X
  refine ⟨Spec.map (CommRingCat.ofHom b), IsPullback.flip ?_⟩
  have : IsLocalization ((Submonoid.powers (X : A)).map (φ)) 𝕃 := by rw [Submonoid.map_powers]; infer_instance
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization (φ) b _ (Submonoid.powers (X : A))
  apply RingHom.ext
  intro x
  simp only [b,IsLocalization.Away.map,RingHom.comp_apply,IsLocalization.map_eq]

/-- The reciprocal-chart overlap in the projective compactification, with coordinates induced by the actual gluing. -/
theorem fourierReciprocalChart_overlap : ∃ i : pullback (j₀) (π) ⟶ Spec (.of (B)), IsPullback (j) i (yC) (xC) := by
  let T := projectiveLineGluingData A
  let a := projectiveLineYIndex A
  let b := projectiveLineXIndex A
  have e : T.V (a,b) = Spec (.of (𝕃)) := by
    simp [T,a,b,projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData', projectiveLineGluingData', projectiveLineXIndex, projectiveLineYIndex]
  have h : eqToHom e.symm ≫ T.f a b = (u) := by
    simp [T,a,b,projectiveLineGluingData,CategoryTheory.GlueData.ofGlueData',CategoryTheory.GlueData'.f',projectiveLineGluingData',projectiveLineXIndex,projectiveLineYIndex]
  let c := T.t a b ≫ T.f b a
  let sq : IsPullback (T.f a b) c (yC) (xC) := IsPullback.of_isLimit (T.vPullbackConeIsLimit a b)
  obtain ⟨z,hz⟩ := fourierReciprocalChart_localization k
  let iso := eqToIso e ≪≫ hz.isoPullback
  refine ⟨iso.inv ≫ c, sq.of_iso iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ (by simp) (by simp) (by simp)⟩
  simp only [Iso.refl_hom, Category.comp_id, iso, Iso.trans_hom, Category.assoc, hz.isoPullback_hom_snd]
  apply (cancel_epi (eqToIso e).inv).mp
  simpa using h


variable [IsAlgClosed k] [NeZero (2 : k)] {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local notation "M" => ModuleCat.{0} R

/-- The gluing comparison transports the punctured-boundary vanishing to the original open immersion of the projective line. -/
theorem fourierProjectiveLine_infinityStalk (t : Spec (.of Ω) ⟶ Spec (.of (Polynomial (Polynomial k))))
    (zero : Polynomial.X ∈ ((t ≫ (π)) default).asIdeal)
    (F : Sheaf (Spec (.of (Polynomial (Polynomial k)))).smallEtaleTopology M)
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero ((Scheme.pointSmallEtale (t ≫ (yC))).sheafFiber.obj (((push (xC) R).rightDerived q).obj F)) := by
  obtain ⟨i,sq⟩ := fourierReciprocalChart_overlap k
  have := fourierReciprocalChart_finiteType k
  let P := arithmeticPullback i M
  let G := ((push (xC) R).rightDerived q).obj F
  let stalk := (Scheme.pointSmallEtale t).sheafFiber («A» := M)
  have h := fourierPuncture_boundaryStalk (π) t (fourierReciprocalChart_genericDimension k) zero
    (P.obj F) a q (coefficientAnnihilator_map P ann) high
  exact (h.of_iso (stalk.mapIso ((EndpointOrthogonality.etaleParameterHigherIso sq R q).app F))).of_iso
    ((arithmeticPullbackStalk (yC) M t).app G).symm

/-- A positive higher direct image under an open immersion has zero restriction to the open. -/
theorem fourierOpen_selfHigher_zero {U X : Scheme.{0}} (u₁ : U ⟶ X) [IsOpenImmersion u₁]
    (F : Sheaf U.smallEtaleTopology M) (n : ℕ) :
    IsZero ((arithmeticPullback u₁ M).obj (((push u₁ R).rightDerived (n+1)).obj F)) := by
  have sq : IsPullback (𝟙 U) (𝟙 U) u₁ u₁ := IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  exact (finite_higherDirectImage_zero (𝟙 U) R _ n).of_iso ((EndpointOrthogonality.etaleParameterHigherIso sq R (n+1)).app F)

/-- For the open affine plane in the projective line over k[s], R^q j_* vanishes for every q > 2 and all binary-power coefficients. -/
theorem fourierProjectiveLine_openHigher_zero
    (F : Sheaf (Spec (.of (Polynomial (Polynomial k)))).smallEtaleTopology M)
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero (((push (xC) R).rightDerived q).obj F) := by
  let G := ((push (xC) R).rightDerived q).obj F
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' (projectiveLine A)).jointlyReflectIsomorphisms M).isZero_iff.mpr
  rintro ⟨_,⟨z⟩⟩
  let ξ := geometricPoint (S := projectiveLine A) z
  change IsZero ((Scheme.pointSmallEtale ξ).sheafFiber.obj G)
  by_cases onOpen : z ∈ Set.range (xC)
  · obtain ⟨w,hw⟩ := onOpen
    obtain ⟨v,hv,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (xC) ξ w (hw.trans (geometricPoint_image _).symm)
    rw [← hv]
    have van : IsZero ((arithmeticPullback (xC) M).obj G) := by
      cases q with
      | zero => omega
      | succ n => exact fourierOpen_selfHigher_zero (xC) F n
    exact ((Scheme.pointSmallEtale v).sheafFiber.map_isZero van).of_iso ((arithmeticPullbackStalk (xC) M v).app G).symm
  · obtain ⟨i,w,hw⟩ := (projectiveLineGluingData A).ι_jointly_surjective z
    obtain ⟨i⟩ := i
    cases i with
    | false => exact False.elim (onOpen ⟨w,hw⟩)
    | true =>
      change (yC) w = z at hw
      obtain ⟨v,hv,hpoint⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (yC) ξ w (hw.trans (geometricPoint_image _).symm)
      rw [← hv]
      apply fourierProjectiveLine_infinityStalk k v _ F a q ann high
      by_contra h
      have mem : (π) (v default) ∈ Set.range (j₀) := by
        change (π) (v default) ∈ Set.range (PrimeSpectrum.comap (algebraMap A D))
        rw [PrimeSpectrum.localization_away_comap_range D (X : A)]
        exact h
      have h' : v default ∈ Set.range (j) := by rwa [Scheme.Pullback.range_snd]
      obtain ⟨b,hb⟩ := h'
      obtain ⟨l,sq⟩ := fourierReciprocalChart_overlap k
      apply onOpen
      refine ⟨l b, ?_⟩
      change (l ≫ (xC)) b = z
      rw [← sq.w,Scheme.Hom.comp_apply,hb,← Scheme.Hom.comp_apply,hv,geometricPoint_image]

end DimensionGrowth
