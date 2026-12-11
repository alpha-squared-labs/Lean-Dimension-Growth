/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeLineClosedFibre

/-! The relative cohomological dimension of finite models of a projective line
over an arbitrary affine base for sheaves killed by a power of two. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open Stacks.EtaleCohomology EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000
variable (A : Type) [CommRing A]
local notation "g" => (projectiveLine A ↘ Spec (CommRingCat.of A))
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X]))
variable {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
local notation "V" => pullback (g) s
local notation "r" => pullback.fst (g) s

/-- On a field fibre each of the two charts is the affine line over the field. -/
theorem fourierRelativeLine_fieldFibreDimension : topologicalKrullDim (V : Scheme.{0}) ≤ 1 := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun z ↦ ?_
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  obtain ⟨i,w,hw⟩ := (projectiveLineGluingData A).ι_jointly_surjective ((r) z)
  let u := (projectiveLineGluingData A).ι i
  have comp : u ≫ (g) = (π₁) := (projectiveLineStructureMorphism A).property i
  obtain ⟨v,rfl⟩ : z ∈ Set.range (pullback.snd u (r)) := by rw [Scheme.Pullback.range_snd]; exact ⟨w,hw⟩
  rw [(pullback.snd u (r)).isOpenEmbedding.topologicalKrullDimAt_eq]
  refine (topologicalKrullDimAt_le_topologicalKrullDim v).trans ?_
  let e := pullbackRightPullbackFstIso (g) s u ≪≫ pullback.congrHom comp rfl ≪≫ fourierPolynomialProjection_fibreIso s
  rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (Polynomial Ω)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  simp

variable {T : Scheme.{0}} (t : T ⟶ projectiveLine A) [IsFinite t]
local notation "h" => t ≫ (g)

include A in
/-- The ordinary small étale groups of the entire geometric fibre vanish above
degree two, including on nonreduced and disconnected finite models. -/
theorem fourierRelativeLine_geometricFibreBound [IsSepClosed Ω] [NeZero (2 : Ω)] (a : ℕ) :
    FourierAnnihilatorBound (pullback (h) s) (2^a) 2 := by
  have : IsProper (g) := projectiveLine_isProper_inst A
  have : IsProper (pullback.snd (g) s) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsProper (g)))
  have : CompactSpace (pullback (g) s : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (g) s)
  have : IsNoetherian (pullback (g) s) := { __ := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (g) s) }
  let c := pullbackRightPullbackFstIso (g) s t
  let v := pullback.snd t (pullback.fst (g) s)
  have : IsFinite v := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsFinite t))
  exact (fourierSeparableCurve_binaryPowerBound (pullback.snd (g) s)
    (fourierRelativeLine_fieldFibreDimension A s) a).finite (c.inv ≫ v)

variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (b : Spec (.of R) ⟶ Spec (.of A))
local notation "Y" => pullback b (h)
local notation "p" => pullback.fst b (h)

/-- The closed fibre is a finite model of the line over the actual residue field. -/
theorem fourierRelativeLine_closedFibreBound [NeZero (2 : IsLocalRing.ResidueField R)] (a : ℕ) :
    FourierAnnihilatorBound (closedFibre R (p)) (2^a) 2 := by
  let u : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) := residueFieldPoint R
  let e : closedFibre R (p) ≅ pullback (h) (u ≫ b) := pullbackSymmetry (p) u ≪≫
    pullbackRightPullbackFstIso b (h) u ≪≫ pullbackSymmetry (u ≫ b) (h)
  exact (fourierRelativeLine_geometricFibreBound A (Ω := IsLocalRing.ResidueField R) (u ≫ b) t a).finite e.hom

private theorem bound_of_restriction {X Z : Scheme.{0}} (i : Z ⟶ X) (n d : ℕ)
    (bound : FourierAnnihilatorBound Z n d)
    (res : ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}), n • 𝟙 F = 0 → ∀ q,
      Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} i F q)) : FourierAnnihilatorBound X n d := by
  let I := etaleAbelianInverseImage.{0,0} i
  have : I.Additive := etaleAbelianInverseImage_additive.{0,0} _
  intro F ann q high
  have := bound (I.obj F) (coefficientAnnihilator_map I ann) q high
  exact (res F ann q).1.subsingleton

/-- For a henselian base change with separably closed residue field of
characteristic different from two the whole local finite model has bound two. -/
theorem fourierRelativeLine_strictLocalBound [NeZero (2 : IsLocalRing.ResidueField R)] (a : ℕ) :
    FourierAnnihilatorBound (Y) (2^a) 2 :=
  bound_of_restriction (closedFibreInclusion R (p)) (2^a) 2
    (fourierRelativeLine_closedFibreBound A t R b a) (fourierRelativeLine_finiteModelComparison A t R b (2^a))

attribute [local instance] geometricGerm_henselian geometricGerm_residue_isSepClosed

/-- An affine base on which two is invertible can have arbitrary dimension.
At every geometric point, the higher direct images of any binary-power module
sheaf on the original finite model have zero stalk in degrees above two. -/
theorem fourierRelativeLine_higherStalk [IsSepClosed Ω] (two : IsUnit (2 : A)) {Λ : Type} [CommRing Λ]
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{0} Λ)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (q : ℕ) (high : 2 < q) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (((push (h) Λ).rightDerived q).obj F)) := by
  have : IsProper (g) := projectiveLine_isProper_inst A
  have : IsProper (h) := inferInstanceAs (IsProper (t ≫ (g)))
  have : QuasiSeparated (h) := inferInstance
  let B := etaleCartierRingGerm s
  let v := (chartOverCone s).pt.hom
  let φ : A →+* IsLocalRing.ResidueField B := (Spec.preimage (residueFieldPoint B ≫ v)).hom
  have : NeZero (2 : IsLocalRing.ResidueField B) := ⟨by simpa only [map_ofNat] using (two.map φ).ne_zero⟩
  let H := (arithmeticPullback (pullback.snd v (h)) (ModuleCat.{0} Λ)).obj F
  have bound := fourierRelativeLine_strictLocalBound A t B v a
  have van := fourierModuleCohomology_zero_of_annihilator H bound
    (coefficientAnnihilator_map (arithmeticPullback (pullback.snd v (h)) (ModuleCat.{0} Λ)) ann) high
  apply IsZero.of_iso _ (strictFibre_qcqsHigherStalk s (h) F q)
  exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections H q).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- The vanishing of the higher direct image as a module sheaf on the affine base. -/
theorem fourierRelativeLine_higherDirectImage (two : IsUnit (2 : A)) {Λ : Type} [CommRing Λ]
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{0} Λ)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (q : ℕ) (high : 2 < q) : IsZero (((push (h) Λ).rightDerived q).obj F) := by
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro x
  exact fourierRelativeLine_higherStalk A (geometricPoint x) t two F a ann q high

end DimensionGrowth
