/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveLineProperThird
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoOpenBinaryBound

/-! The geometric fibres of the relative projective line have binary cohomological dimension at most two. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "D" => Localization.Away (Polynomial.X : A)
local notation "φ" => Polynomial.mapRingHom (Polynomial.C : k →+* A)
local notation "π" => Spec.map (CommRingCat.ofHom (φ))
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* B))
local notation "j₀" => Spec.algebraMap A D
local notation "xC" => projectiveLineXChart A
local notation "yC" => projectiveLineYChart A
local notation "P" => projectiveLine A
local notation "g" => (projectiveLine A ↘ Spec (CommRingCat.of (Polynomial k)))

theorem fourierProjectiveLine_chartCover : (xC).opensRange ⊔ (yC).opensRange = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨⟨i⟩,y,hy⟩ := (projectiveLineGluingData A).ι_jointly_surjective z
  cases i with
  | false => exact Or.inl ⟨y,hy⟩
  | true => exact Or.inr ⟨y,hy⟩

theorem fourierProjectiveLine_chartOverlapAffine : IsAffineOpen ((xC).opensRange ⊓ (yC).opensRange) := by
  let j := pullback.snd (j₀) (π)
  have : IsAffineHom j := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsAffineHom (j₀)))
  have : IsAffine (pullback (j₀) (π)) := isAffine_of_isAffineHom j
  obtain ⟨l,sq⟩ := fourierReciprocalChart_overlap k
  have eq : j.opensRange = (yC) ⁻¹ᵁ (xC).opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range (pullback.snd (j₀) (π)) = (yC) ⁻¹' Set.range (xC)
    rw [← Scheme.Pullback.range_fst, ← sq.isoPullback_hom_fst, Scheme.Hom.comp_base,TopCat.coe_comp,sq.isoPullback.hom.surjective.range_comp]
  have eq' : (j ≫ (yC)).opensRange = (xC).opensRange ⊓ (yC).opensRange := by
    rw [Scheme.Hom.opensRange_comp,eq,Scheme.Hom.image_preimage_eq_opensRange_inf,inf_comm]
  rw [← eq']
  exact isAffineOpen_opensRange _

theorem fourierProjectiveLine_locallyFiniteType : LocallyOfFiniteType (g) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover («P» := @LocallyOfFiniteType.{0}) (projectiveLineGluingData A).openCover).mpr
  intro i
  change (projectiveLineGluingData A).J at i
  change LocallyOfFiniteType ((projectiveLineGluingData A).ι i ≫ (g))
  have e : (projectiveLineGluingData A).ι i ≫ (g) = (π₁) := (projectiveLineStructureMorphism A).property i
  rw [e]
  exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap A B))

variable {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ Spec (CommRingCat.of (Polynomial k)))
local notation "V" => pullback (g) t
local notation "r" => pullback.fst (g) t
local notation "p" => pullback.snd (g) t

/-- At a point of either standard chart the fibre is locally the affine line over the given field. -/
theorem fourierProjectiveLine_fieldFibreDimension : topologicalKrullDim (V : Scheme.{0}) ≤ 1 := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun z ↦ ?_
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  obtain ⟨i,w,hw⟩ := (projectiveLineGluingData A).ι_jointly_surjective ((r) z)
  let u := (projectiveLineGluingData A).ι i
  have comp : u ≫ (g) = (π₁) := (projectiveLineStructureMorphism A).property i
  obtain ⟨v,rfl⟩ : z ∈ Set.range (pullback.snd u (r)) := by rw [Scheme.Pullback.range_snd]; exact ⟨w,hw⟩
  rw [(pullback.snd u (r)).isOpenEmbedding.topologicalKrullDimAt_eq]
  refine (topologicalKrullDimAt_le_topologicalKrullDim v).trans ?_
  let e := pullbackRightPullbackFstIso (g) t u ≪≫ pullback.congrHom comp rfl ≪≫ fourierPolynomialProjection_fibreIso t
  rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (Polynomial Ω)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  simp

variable [IsSepClosed Ω] [NeZero (2 : Ω)]
/-- The ordinary fibre over every geometric point, on its actual small site and for every binary-power sheaf. -/
theorem fourierProjectiveLine_geometricFibreBound (a : ℕ) : FourierAnnihilatorBound (V) (2^a) 2 := by
  have : IsAffineHom (r) := MorphismProperty.pullback_fst _ _ (isAffineHom_of_isAffine t)
  have := fourierProjectiveLine_locallyFiniteType k
  have : LocallyOfFiniteType (p) := MorphismProperty.pullback_snd _ _ this
  let U := (r) ⁻¹ᵁ (xC).opensRange
  let W := (r) ⁻¹ᵁ (yC).opensRange
  have cover : U ⊔ W = ⊤ := by
    change (r) ⁻¹ᵁ ((xC).opensRange ⊔ (yC).opensRange) = _
    rw [fourierProjectiveLine_chartCover]; rfl
  have aff (O : (V).Opens) (h : IsAffineOpen O) : FourierAnnihilatorBound O.toScheme (2^a) 1 := by
    have : IsAffine O.toScheme := h
    exact fourierSeparableAffineCurve_binaryPowerBound (O.ι ≫ (p)) ((quasiFinite_dimension_le O.ι).trans (fourierProjectiveLine_fieldFibreDimension k t)) a
  apply fourierMayerVietoris_binaryBound (V) U W cover _ 1
  · exact aff _ ((isAffineOpen_opensRange (xC)).preimage (r))
  · exact aff _ ((isAffineOpen_opensRange (yC)).preimage (r))
  · exact aff _ ((fourierProjectiveLine_chartOverlapAffine k).preimage (r))

local notation "M" => ModuleCat.{0} (ZMod 2)
section Comparison

/-- For the actual third proper base-change map the geometric target is zero. -/
theorem fourierProjectiveLine_thirdTarget (F : Sheaf (projectiveLine A).smallEtaleTopology M) :
    IsZero ((((sheafSections (V).smallEtaleTopology M).obj (op (baseObject (V)))).rightDerived 3).obj
      ((arithmeticPullback (r) M).obj F)) := by
  have h := fourierProjectiveLine_geometricFibreBound k t 1
  let G := (arithmeticPullback (r) M).obj F
  have van := fourierModuleCohomology_zero_of_annihilator G (m := 2) (d := 2) (by simpa using h)
    (coefficientAnnihilator_of_ring G (ZMod.natCast_self 2)) (q := 3) (by decide)
  exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections G 3).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- Injectivity on geometric stalks in degree three, the portion of proper base change needed on the plane. -/
def FourierProjectiveLineThirdInjective : Prop :=
  ∀ (F : Sheaf (projectiveLine A).smallEtaleTopology M) (z : Spec (CommRingCat.of (Polynomial k))),
    Mono (stalkToFibre (g) F (geometricPoint z) 3)

theorem fourierProjectiveLine_properThird_of_injective [NeZero (2 : k)] (inj : FourierProjectiveLineThirdInjective k) :
    FourierProjectiveLineProperThird k := by
  intro F
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' (Spec (CommRingCat.of (Polynomial k)))).jointlyReflectIsomorphisms M).isZero_iff.mpr
  rintro ⟨_,⟨z⟩⟩
  let u := geometricPoint (S := Spec (CommRingCat.of (Polynomial k))) z
  let φ₀ := (Spec.preimage (u ≫ Spec.algebraMap k A)).hom
  have : NeZero (2 : SeparableClosure ((Spec (CommRingCat.of (Polynomial k))).residueField z)) :=
    ⟨fun h ↦ NeZero.ne (2 : k) (φ₀.injective (by simpa only [map_ofNat,map_zero] using h))⟩
  have := inj F z
  exact IsZero.of_mono (stalkToFibre (g) F u 3) (fourierProjectiveLine_thirdTarget k u F)

theorem fourierAffinePlane_binaryBound_of_properBaseChange [IsAlgClosed k] [NeZero (2 : k)] (inj : FourierProjectiveLineThirdInjective k) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 :=
  fourierAffinePlane_binaryBound_of_proper k (fourierProjectiveLine_properThird_of_injective k inj)
end Comparison
end DimensionGrowth
