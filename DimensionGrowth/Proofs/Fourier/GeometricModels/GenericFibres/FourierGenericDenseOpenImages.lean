/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericOrdinaryAmplitude
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericClosedSupport
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericCompactification
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! The dense-open dévissage in Deligne, Th. finitude 1.9, for ordinary
constructibility with binary-power coefficients. Both immersions from the
open use the very same direct image to the base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k Λ : Type) [Field k] [IsSepClosed k] [NeZero (2 : k)] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "Con" => IsConstructibleEtaleModule Λ

/-- The complement of an open dense on the specified fibre has strictly
smaller fibre dimension. No reducedness or irreducibility of the fibre is
required. -/
theorem fiberDimension_closedComplement_lt {X S Z : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ S) (s : S) (O : X.Opens) (i : Z ⟶ X) [IsClosedImmersion i]
    (comp : Set.range i.base = (O : Set X)ᶜ) (n : ℕ) (dim : topologicalKrullDim (f.fiber s) ≤ n)
    (dense : Dense (Subtype.val ⁻¹' (O : Set X) : Set (f ⁻¹' {s}))) :
    topologicalKrullDim ((i ≫ f).fiber s) < n := by
  let g : ((i ≫ f) ⁻¹' {s}) → (f ⁻¹' {s}) := fun x ↦ ⟨i x.1,x.2⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ ((i ≫ f).fiberHomeo s).isHomeomorph]
  rw [IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo s).isHomeomorph] at dim
  apply topologicalKrullDim_lt_of_isClosed_of_interior_eq_empty
    ((O.isOpen.preimage continuous_subtypeVal).isClosed_compl) dense.interior_compl dim (g := g)
    ((i.isEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict (fun x ↦ (g x).2))
  rintro _ ⟨z,rfl⟩
  change i z.1 ∈ (O : Set X)ᶜ
  rw [← comp]
  exact Set.mem_range_self z.1

/-- On a separated model over an affine integral base, one composite on
a fibrewise dense open gives all the ordinary higher direct images for the
original constructible sheaf, assuming the smaller generic dimension step.
A single open of the base works in every degree. -/
theorem genericOrdinaryImages_of_denseOpen_composite {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) {X Y S : Scheme.{0}} [IsIntegral S] [IsAffine S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : A X) (hc : (Con) F)
    (O : X.Opens) (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) ≤ n)
    (dense : Dense (Subtype.val ⁻¹' (O : Set X) : Set ((j ≫ b) ⁻¹' {genericPoint S})))
    (B : S.Opens) (nb : (B : Set S).Nonempty)
    (composite : ∀ q : ℕ, (Con) ((I B.ι).obj (((D (O.ι ≫ j ≫ b)).rightDerived q).obj ((I O.ι).obj F)))) :
    HasGenericOrdinaryImages Λ b j F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace j
  have : IsNoetherian X := ⟨⟩
  let v := O.ι
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨(O : Set X)ᶜ,O.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)
  let i := J.subschemeι
  have r : Set.range i.base = (O : Set X)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have cm : Set.range v.base = (Set.range i.base)ᶜ := by
    rw [r,compl_compl]
    exact O.range_ι
  have smaller : topologicalKrullDim (((i ≫ j) ≫ b).fiber (genericPoint S)) < n := by
    rw [Category.assoc]
    exact fiberDimension_closedComplement_lt (j ≫ b) _ O i r n dim dense
  have nd : (n : WithBot ℕ∞) < (↑(n+1:ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.lt_succ_self n
  have d := (dimension_preimage_le v (j ≫ b) (genericPoint S)).trans_lt (dim.trans_lt nd)
  have c := isConstructibleEtaleModule_etaleModuleInverseImage Λ v F hc
  obtain ⟨B₁,ne₁,first⟩ := genericOrdinaryImages_separated_affineBase k Λ ih s (j ≫ b) v _ c d B nb composite
  have second := genericOrdinaryImages_separated_affineBase k Λ ih s b (v ≫ j) _ c
    (by rwa [Category.assoc]) B nb (by rwa [Category.assoc])
  obtain ⟨e,le⟩ := exists_sourceDimension_bound (j ≫ b ≫ s)
  obtain ⟨W,ne,low⟩ := genericOrdinaryImages_openClosed_window k Λ ih s b j v i cm smaller F hc (e+e)
    B₁ ne₁ (fun q _ ↦ first q) second
  refine ⟨W,ne,fun q ↦ ?_⟩
  by_cases hq : q ≤ e+e
  · exact low q hq
  · let U := b ⁻¹ᵁ W
    have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : IsNoetherian U.toScheme := ⟨⟩
    have : (IsConstructibleEtaleModule (X := U.toScheme) Λ).IsSerreClass := constructibleSerre Λ U.toScheme
    exact (Con).prop_of_isZero ((I U.ι).map_isZero
      (ordinaryModuleImage_zero_above_twice_dimension k Λ j (j ≫ b ≫ s) e le a ann F q (lt_of_not_ge hq)))

end DimensionGrowth.Fourier
