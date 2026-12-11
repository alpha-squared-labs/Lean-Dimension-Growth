/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericComplexWindow
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseOrderTruncations
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.CompositionData
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Specialization of the generic ordinary-image induction to a field and
to the actual finite-level truncation for the Fourier coefficient orders. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "H" S:arg h:arg => DerivedCategory.Plus.homologyFunctor (A S) h
local notation "Con" => IsConstructibleEtaleModule Λ

/-- The generic-open conclusion over a field controls the original sheaves
on the entire ambient scheme in every degree. -/
theorem immersion_directImages_of_genericOrdinaryImagesBelow {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {V Y : Scheme.{0}} (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j] (dim : topologicalKrullDim V < n)
    (F : A V) (hc : (Con) F) (q : ℕ) : (Con) (((D j).rightDerived q).obj F) := by
  let f := j ≫ b
  obtain ⟨W,⟨w,hw⟩,good⟩ := ih (𝟙 _) b j F hc
    ((f.fiberι _).isEmbedding.isInducing.topologicalKrullDim_le.trans_lt dim)
  have top : W = ⊤ := eq_top_iff.2 fun x _ ↦ (Subsingleton.elim w x) ▸ hw
  have all : b ⁻¹ᵁ W = ⊤ := by simp [top]
  let M := ((D j).rightDerived q).obj F
  have restricted : (Con) ((I Y.topIso.hom).obj M) := by
    have r := good q
    change (Con) ((I (b ⁻¹ᵁ W).ι).obj M) at r
    rw [all] at r
    exact r
  have c := (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ Y.topIso.inv Y.topIso.hom).app M).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ Y.topIso.inv _ restricted)
  rw [Iso.inv_hom_id] at c
  exact (Con).prop_of_iso ((etaleModuleInverseImageIdIso Λ Y).app M) c

/-- For a separated finite-type morphism, compactification and Leray reduce
all ordinary images over a field to the same generic induction for immersions.
The bound is on the source, independently of the chosen compactification. -/
theorem separated_directImages_of_genericOrdinaryImagesBelow {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {V Y : Scheme.{0}} (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    (f : V ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (dim : topologicalKrullDim V < n)
    (F : A V) (hc : (Con) F) (q : ℕ) : (Con) (((D f).rightDerived q).obj F) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨P,qc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let j := P.immersion
  let π := P.toBase
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion P.immersion)
  have : QuasiCompact j := qc
  have : IsProper π := P.property.2
  let S₀ := (DerivedCategory.Plus.singleFunctor (A V) 0).obj F
  have : S₀.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A V) 0).obj F).IsGE 0)
  let M := (D j).rightDerivedFunctorPlus.obj S₀
  have cmp := (Stacks.DerivedIndexing.rightDerivedIso (D f) q).app F ≪≫
    (H Y (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} Λ j π f P.immersion_comp_toBase'.symm).app S₀)
  apply (Con).prop_of_iso cmp.symm
  apply boundedBelow_directImage_cohomology_constructible Λ π M 0 (q:ℤ) ((D j).isGE_rightDerivedFunctorPlus_obj S₀ 0)
  intro h nonneg _ r _
  obtain ⟨z,rfl⟩ : ∃ z : ℕ, (z:ℤ) = h := ⟨h.toNat,Int.toNat_of_nonneg nonneg⟩
  apply proper_higherDirectImage_constructible Λ π
  apply (Con).prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso (D j) z).app F)
  exact immersion_directImages_of_genericOrdinaryImagesBelow k Λ ih (π ≫ b) j dim F hc z

/-- One residue-coefficient generic induction in source dimensions through
`m` gives the actual Fourier-order perverse truncation at every positive
precision. The induction is tested only over `ZMod 2`. -/
theorem characterOrderLevel_perverseTruncations_of_genericOrdinaryImagesBelow
    {K : Type} [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar K ℂ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (m : ℕ) (hi : IsUnit (2 : Ω))
    (ih : GenericOrdinaryImagesBelow Ω (ZMod 2) (m+1)) (a : ℕ) :
    HasVectorPerverseTruncations Ω m (characterOrderLevel ι ψ (a+1)) := by
  apply characterOrderLevel_perverseTruncations_of_smoothDirectImages ι ψ Ω m hi a
  intro S _ _ j _ e _ L loc q _ _
  let p := fourierVectorBase Ω m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth e _
  have : IsNormal (Spec (.of Ω)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal S := isNormal_of_smooth (j ≫ p)
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  apply lisseImage_primePower_of_residueLisse 2 a j q _ L loc
  intro r _ G localG
  apply immersion_directImages_of_genericOrdinaryImagesBelow Ω (ZMod 2) ih p j _ G
    (isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant (ZMod 2) localG) r
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e (j ≫ p)]
  exact_mod_cast Nat.lt_succ_of_le (vectorSmoothStratum_dimension_le Ω m j e)

end DimensionGrowth.Fourier
