/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericBinaryFiniteness
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericDyadicFiniteness
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinaryFieldExtension
import all DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseRadicialCharts
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Descent of ordinary higher direct image constructibility along the
algebraic closure of the ground field, by field-extension base change
(Stacks 0F1C) and surjective descent of constructibility (Stacks 095Q). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.FieldExtensionBaseChange
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

local notation "I" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
local notation "D" R:arg f:arg => etaleModuleDirectImage.{0,0} R f
local notation "A" R:arg X:arg => EtaleModules.{0,0} R X

variable (k : Type) [Field k] [NeZero (2 : k)]

/-- For a separated finite-type morphism over any field of characteristic
different from two, every ordinary higher direct image of a constructible
binary sheaf is constructible on the original target. -/
theorem arithmeticSeparatedOrdinaryImages_binary {X Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (F : A (ZMod 2) X) (c : IsConstructibleEtaleModule (ZMod 2) F) (q : ℕ) :
    IsConstructibleEtaleModule (ZMod 2) (((D (ZMod 2) f).rightDerived q).obj F) := by
  let L := AlgebraicClosure k
  let t := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let u := pullback.snd t p
  let v := pullback.snd t (f ≫ p)
  let b := pullback.fst t p
  let g := FieldExtensionBaseChange.baseChangeMap t p (f ≫ p) f rfl
  have hb := (isPullback_baseChangeMap t p (f ≫ p) f rfl).flip
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback hb inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback hb inferInstance
  have : IsSeparated g := MorphismProperty.of_isPullback hb inferInstance
  have : LocallyOfFiniteType b := MorphismProperty.pullback_fst t p ‹LocallyOfFiniteType p›
  have : QuasiCompact b := MorphismProperty.pullback_fst t p ‹QuasiCompact p›
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian (pullback t p) := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace (pullback t p).carrier := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian (pullback t p) := ⟨⟩
  have : Surjective t := ⟨fun _ ↦ ⟨default,Subsingleton.elim _ _⟩⟩
  have : Surjective u := MorphismProperty.pullback_snd t p ‹Surjective t›
  have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k L)).mpr (NeZero.ne (2 : k))⟩
  obtain ⟨e,le⟩ := exists_sourceDimension_bound (g ≫ b)
  apply constructibleResidueModule_of_surjective 2 u
  apply (IsConstructibleEtaleModule (X:=pullback t p) (ZMod 2)).prop_of_iso (ordinaryImage_fieldExtensionIso k L 2
    (isUnit_iff_ne_zero.mpr (by simpa using (NeZero.ne (2 : k)))) p f F q).symm
  exact separated_directImages_of_genericOrdinaryImagesBelow L (ZMod 2) (genericOrdinaryImagesBelow_binary L e) b g
    (le.trans_lt (by exact_mod_cast Nat.lt_succ_self e)) _ (isConstructibleEtaleModule_etaleModuleInverseImage _ v F c) q

/-- The separated ordinary-image theorem for every finite commutative dyadic
coefficient ring over the given ground field. -/
theorem arithmeticSeparatedOrdinaryImages_dyadic (Λ : Type) [CommRing Λ] [Finite Λ]
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) {X Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (F : A Λ X) (c : IsConstructibleEtaleModule Λ F) (q : ℕ) :
    IsConstructibleEtaleModule Λ (((D Λ f).rightDerived q).obj F) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  exact ordinaryImage_dyadic_of_binary Λ a ann f q (fun G cg ↦ arithmeticSeparatedOrdinaryImages_binary k p f G cg q) F c

/-- The original arithmetic base itself works simultaneously for all degrees
of the generic ordinary-image test, for every finite dyadic ring. -/
theorem arithmeticGenericOrdinaryImagesBelow_dyadic (Λ : Type) [CommRing Λ] [Finite Λ]
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) (n : ℕ) : GenericOrdinaryImagesBelow k Λ n := by
  intro X Y S _ s _ _ b _ _ j _ _ F c _
  have : LocallyOfFiniteType j := IsImmersion.instLocallyOfFiniteType j
  exact ⟨⊤,Set.univ_nonempty,fun q ↦ isConstructibleEtaleModule_etaleModuleInverseImage Λ _ _
    (arithmeticSeparatedOrdinaryImages_dyadic k Λ a ann (b ≫ s) j F c q)⟩

end DimensionGrowth.Fourier
