/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.CompositionData
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! The compactification step of generic ordinary direct-image finiteness. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "C" => IsConstructibleEtaleModule Λ

/-- On a proper model over an affine base, finite affine charts supply the
coordinates needed for the generic-dimension induction. -/
theorem genericOrdinaryImages_proper_affineBase {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {V Y S : Scheme.{0}} [IsIntegral S] [IsAffine S] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (b : Y ⟶ S) [IsProper b]
    (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : A V) (hc : (C) F)
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < (n+1:ℕ))
    (B : S.Opens) (nb : (B : Set S).Nonempty)
    (base : ∀ q : ℕ, (C) ((I B.ι).obj (((D (j ≫ b)).rightDerived q).obj F))) :
    HasGenericOrdinaryImages Λ b j F := by
  classical
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun U : Y.affineOpens ↦ (U : Set Y))
    (fun U ↦ U.1.isOpen) fun y _ ↦ by
      obtain ⟨_,⟨U,hU,rfl⟩,hy,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U,hU⟩,hy⟩
  let O (a : {U // U ∈ t}) : Y.Opens := a.1.1
  have cov : ⨆ a, O a = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ ?_
    obtain ⟨U,hU,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U,hU⟩,hy⟩
  have embeddings (a : {U // U ∈ t}) :=
    letI : IsAffine (O a).toScheme := a.1.2
    exists_isClosedImmersion_affineSpace ((O a).ι ≫ b)
  choose d e closed fac using embeddings
  exact genericOrdinaryImages_proper_coordinateStep k Λ ih s b j F hc dim O cov
    (fun a ↦ ULift.{0} (Fin (d a))) e fac B nb base

/-- For separated finite-type models over an affine base, Nagata compactification
and open base change reduce the induction step to the ordinary direct images
of the composite on a nonempty base open. -/
theorem genericOrdinaryImages_separated_affineBase {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {V Y S : Scheme.{0}} [IsIntegral S] [IsAffine S] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b]
    [IsSeparated b] (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : A V) (hc : (C) F)
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < (n+1:ℕ))
    (B : S.Opens) (nb : (B : Set S).Nonempty)
    (base : ∀ q : ℕ, (C) ((I B.ι).obj (((D (j ≫ b)).rightDerived q).obj F))) :
    HasGenericOrdinaryImages Λ b j F := by
  obtain ⟨P,qc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace b
  let u := P.immersion
  let π := P.toBase
  have : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion P.immersion)
  have : QuasiCompact u := qc
  have : IsProper π := P.property.2
  have fac : u ≫ π = b := P.immersion_comp_toBase'
  have comp : (j ≫ u) ≫ π = j ≫ b := by rw [Category.assoc,fac]
  obtain ⟨W,ne,good⟩ := genericOrdinaryImages_proper_affineBase k Λ ih s π (j ≫ u) F hc
    (by rwa [comp]) B nb (by rwa [comp])
  refine ⟨W,ne,fun q ↦ ?_⟩
  let G := π ⁻¹ᵁ W
  let M := ((D (j ≫ u)).rightDerived q).obj F
  let v := u ∣_ G
  have com : v ≫ G.ι = (u ⁻¹ᵁ G).ι ≫ u := morphismRestrict_ι u G
  have c := (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ v G.ι).app M).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ v _ (good q))
  rw [com] at c
  have e := openBaseChange_higherDirectImage Λ (j ≫ u) u (𝟙 V) j
    (IsPullback.of_horiz_isIso_mono ⟨by simp⟩) F q ≪≫ ((D j).rightDerived q).mapIso
      ((etaleModuleInverseImageIdIso Λ V).app F)
  rw [← fac]
  exact (C).prop_of_iso (((I (u ⁻¹ᵁ G).ι).mapIso e))
    ((C).prop_of_iso ((etaleModuleInverseImageCompIso Λ (u ⁻¹ᵁ G).ι u).app M) c)

end DimensionGrowth.Fourier
