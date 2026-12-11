/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFiniteEtaleLisse
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerre.FiniteTypeLocallyConstant

/-! Generic local constancy of the ordinary cohomology of the actual
Artin–Schreier–Kummer compact direct image at finite coefficient level. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf

namespace DimensionGrowth.Fourier

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A R Λ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    (q : R →+* Λ) (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (r : A) (χ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (Y : B.Scheme)
    [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
    (π : Spec (.of A) ⟶ Y.obj) [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π]
    (j : CompactificationOf (Over.mk π))

local notation "K₀" => (DerivedCategory.Plus.singleFunctor _ 0).obj
  (finiteEtaleSignedCoefficient q u et r χ)
local notation "Hπ" i:arg => (DerivedCategory.Plus.homologyFunctor _ i).obj
  ((derivedLowerShriek.{0,0} π j Λ).obj (K₀))

include hA

/-- Stacks 0GL0 applies to every cohomological degree of the signed
coefficient and every compactification of a separated finitely presented chart. -/
theorem signedCompact_constructible (unit : IsUnit u) (two : IsUnit (2:A)) (i : ℤ) :
    IsBigSiteConstructibleEtaleModule B Y Λ (Hπ i) := by
  let X := B.obj _ hA
  let F := finiteEtaleSignedCoefficient q u et r χ
  have hF : IsBigSiteConstructibleEtaleModule B X Λ F :=
    isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X Λ _
      ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B X Λ F).2
        (finiteEtaleSignedCoefficient_lisse q u et r χ unit two))
  exact (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible
    B (X := X) (Y := Y) π j Λ).1 (K₀)
    (fun d ↦ ⟨isConstructibleEtaleModule_homology_singleFunctor hF d,
      isTorsionEtaleModule_of_finite Λ _ _⟩) i

/-- At every generic point of a reduced target, the actual compact cohomology
sheaf in degree `i` is finite type locally constant on a neighbourhood.
The chart may have positive-dimensional fibres. -/
theorem signedCompact_genericLisse [IsReduced Y.obj] (unit : IsUnit u) (two : IsUnit (2:A))
    (i : ℤ) {η : Y.obj} (hη : η ∈ genericPoints Y.obj) :
    ∃ (U : B.Scheme) (o : U ⟶ Y), IsOpenImmersion (B.inclusion.map o) ∧
      η ∈ Set.range (B.inclusion.map o).base ∧ IsFiniteTypeLocallyConstant Λ U.obj.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} Λ (B.inclusion.map o)).obj (Hπ i)) :=
  exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B Y _
    (signedCompact_constructible q u et r χ B hA Y π j unit two i) hη

/-- One neighbourhood of the specified generic point works simultaneously for
all degrees in a finite set. On an irreducible target this neighbourhood is
dense. -/
theorem signedCompact_commonGenericOpen [IsReduced Y.obj] (unit : IsUnit u) (two : IsUnit (2:A))
    (degrees : Finset ℤ) {η : Y.obj} (hη : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V → ∀ i ∈ degrees,
      IsFiniteTypeLocallyConstant Λ U.toScheme.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} Λ U.ι).obj (Hπ i)) := by
  induction degrees using Finset.induction_on with
  | empty => exact ⟨⊤, trivial, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V, hV, loc⟩ := ih
    obtain ⟨W, o, ho, hW, locW⟩ := signedCompact_genericLisse q u et r χ B hA Y π j unit two i hη
    let f := B.inclusion.map o
    have : IsOpenImmersion f := ho
    refine ⟨f.opensRange ⊓ V, ⟨hW, hV⟩, ?_⟩
    intro U hU d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset Λ f locW U
        (by rw [Scheme.Opens.range_ι]; exact hU.trans inf_le_left)
    · exact loc U (hU.trans inf_le_right) d hd

/-- For a fixed finite precision and chart, one neighbourhood of the generic
point works for every degree. Stacks 0G2A bounds the amplitude before the open
is chosen. -/
theorem signedCompact_allDegreesGenericOpen [IsReduced Y.obj] (unit : IsUnit u) (two : IsUnit (2:A))
    {η : Y.obj} (hη : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ i : ℤ, IsFiniteTypeLocallyConstant Λ V.toScheme.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ V.ι).obj (Hπ i)) := by
  let F := derivedLowerShriek.{0,0} π j Λ
  have low : (F.obj (K₀)).IsGE 0 := isGE_derivedLowerShriek_obj Λ π j (K₀) 0
  obtain ⟨N, bound⟩ := exists_isLE_derivedLowerShriek_of_isTorsionPlus Λ π j
  have high : (F.obj (K₀)).IsLE (0 + (N:ℤ)) := (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp
    (bound (K₀) (fun d ↦ isTorsionEtaleModule_of_finite Λ _ _) 0 inferInstance)
  obtain ⟨V, hV, loc⟩ := signedCompact_commonGenericOpen q u et r χ B hA Y π j unit two (Finset.Icc 0 (N:ℤ)) hη
  refine ⟨V, hV, fun i ↦ ?_⟩
  by_cases inside : i ∈ Finset.Icc 0 (N:ℤ)
  · exact loc V le_rfl i inside
  · have zero : IsZero (Hπ i) := by
      rw [Finset.mem_Icc] at inside
      by_cases neg : i < 0
      · exact DerivedCategory.Plus.isZero_homology_of_isGE (F.obj (K₀)) 0 i neg
      · exact DerivedCategory.Plus.isZero_homology_of_isLE (F.obj (K₀)) (0 + (N:ℤ)) i (by omega)
    exact isFiniteTypeLocallyConstant_congr _ Λ
      ((etaleModuleInverseImage.{0,0} Λ V.ι).map_isZero zero).isoZero.symm
      (isFiniteTypeLocallyConstant_zero _ Λ)

section CharacterOrder
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λₙ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "qₙ" n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))
omit hA

/-- Ordinary compact cohomology with the signed character reduced in its own
dyadic order at precision `2^(n+1)`. -/
abbrev signedOrderCompactCohomology (n : ℕ) (i : ℤ) : EtaleModules.{0,0} (Λₙ n) Y.obj :=
  (DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} π j (Λₙ n)).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (finiteEtaleSignedCoefficient (qₙ n) u et r
      (originalOrderCharacter ι ψ n))))

include hA

/-- Any finite list of precisions in the original character order has a common
generic neighbourhood on which every cohomology sheaf at every listed
precision is locally constant. The open can depend on the list. -/
theorem signedOrder_commonGenericOpen [IsReduced Y.obj] (unit : IsUnit u) (odd : ringChar k ≠ 2)
    (levels : Finset ℕ) {η : Y.obj} (hη : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ n ∈ levels, ∀ i : ℤ,
      IsFiniteTypeLocallyConstant (Λₙ n) V.toScheme.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} (Λₙ n) V.ι).obj (signedOrderCompactCohomology u et r B Y π j ι ψ n i)) := by
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  induction levels using Finset.induction_on with
  | empty => exact ⟨⊤, trivial, by simp⟩
  | @insert n s hn ih =>
    obtain ⟨V, hV, loc⟩ := ih
    obtain ⟨W, hW, locW⟩ := signedCompact_allDegreesGenericOpen (qₙ n) u et r
      (originalOrderCharacter ι ψ n) B hA Y π j unit two hη
    refine ⟨W ⊓ V, ⟨hW, hV⟩, ?_⟩
    intro d hd i
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset _ W.ι (locW i) _
        (by simp only [Scheme.Opens.range_ι]; exact inf_le_left)
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset _ V.ι (loc d hd i) _
        (by simp only [Scheme.Opens.range_ι]; exact inf_le_right)

end CharacterOrder
end DimensionGrowth.Fourier
