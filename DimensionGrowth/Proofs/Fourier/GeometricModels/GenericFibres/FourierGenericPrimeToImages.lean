/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericDenseOpenImages
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePrimeToCovers
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PrimeToEllConnectedCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseCohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Deligne's generic immersion induction with a lisse input on the
dense open. A connected cover of degree prime to the residue coefficient
characteristic, chosen for that input, works in all ordinary degrees. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (ZMod ℓ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (ZMod ℓ) f
local notation "Con" => IsConstructibleEtaleModule (ZMod ℓ)

/-- An individual connected prime-to-ℓ cover with a constant-quotient
filtration of the pullback suffices for all degrees and on the same
base open as its rank-one ordinary images. -/
theorem hasGenericOrdinaryImages_lisse_of_primeToCovers {X Y S : Scheme.{0}} [ConnectedSpace X]
    [IsNoetherian Y] (b : Y ⟶ S) (f : X ⟶ Y) (L : EtaleModules.{0,0} (ZMod ℓ) X)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology L)
    (covers : ∀ (T : Scheme.{0}) (v : T ⟶ X) [IsFinite v] [Etale v] [ConnectedSpace T]
      (r : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v r], ¬ ℓ ∣ r →
        HasGenericOrdinaryImages (ZMod ℓ) b (v ≫ f) (unitSheaf (X := T) ℓ)) :
    HasGenericOrdinaryImages (ZMod ℓ) b f L := by
  obtain ⟨T,v,r,fin,et,conn,rank,prime,Z,zero,last⟩ :=
    exists_connected_primeToEll_finiteEtale_relSeries_constantRankOneStep (Fact.out : ℓ.Prime) L loc
  obtain ⟨u,t,split⟩ := exists_comp_eq_id_directImage_inverseImage v r prime L
  let retr : Retract L ((D v).obj ((I v).obj L)) := ⟨u,t,split⟩
  obtain ⟨W,ne,good⟩ := covers T v r prime
  let U := b ⁻¹ᵁ W
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := ⟨⟩
  let P := (IsConstructibleEtaleModule (X := U.toScheme) (ZMod ℓ)).inverseImage (I U.ι)
  have : (IsConstructibleEtaleModule (X := U.toScheme) (ZMod ℓ)).IsSerreClass := constructibleSerre (ZMod ℓ) U.toScheme
  have : P.IsSerreClass := inferInstanceAs (ObjectProperty.IsSerreClass ((IsConstructibleEtaleModule (ZMod ℓ)).inverseImage (I U.ι)))
  refine ⟨W,ne,fun q ↦ ?_⟩
  exact P.prop_of_mono (retr.map ((D f).rightDerived q)).i
    (P.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (ZMod ℓ) v f _ q)
      (constantFiltration_directImage_serre ℓ (v ≫ f) q P (good q) _ Z zero last))

/-- For arbitrary constructible binary sheaves on the original immersed
source, a connected generically dense open where the sheaf is lisse only
needs the constant binary direct image of connected odd-degree covers to
the base. Each cover may use its own open of the base. -/
theorem genericOrdinaryImages_of_lisseDenseOpen_oddCovers (k : Type) [Field k] [IsSepClosed k]
    [NeZero (2 : k)] {n : ℕ} (ih : GenericOrdinaryImagesBelow k (ZMod 2) n)
    {X Y S : Scheme.{0}} [IsIntegral S] [IsAffine S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : EtaleModules.{0,0} (ZMod 2) X)
    (hc : IsConstructibleEtaleModule (ZMod 2) F) (O : X.Opens) [ConnectedSpace O.toScheme]
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) ≤ n)
    (dense : Dense (Subtype.val ⁻¹' (O : Set X) : Set ((j ≫ b) ⁻¹' {genericPoint S})))
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 2) O.toScheme.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (ZMod 2) O.ι).obj F))
    (cov : ∀ (T : Scheme.{0}) (v : T ⟶ O.toScheme) [IsFinite v] [Etale v] [ConnectedSpace T]
      (r : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v r], ¬ 2 ∣ r →
        HasGenericOrdinaryImages (ZMod 2) (𝟙 S) (v ≫ O.ι ≫ j ≫ b) (unitSheaf (X := T) 2)) :
    HasGenericOrdinaryImages (ZMod 2) b j F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  obtain ⟨B,ne,good⟩ := hasGenericOrdinaryImages_lisse_of_primeToCovers 2 (𝟙 S) (O.ι ≫ j ≫ b) _ loc cov
  exact genericOrdinaryImages_of_denseOpen_composite k (ZMod 2) ih 1 (by decide)
    s b j F hc O dim dense ((𝟙 S) ⁻¹ᵁ B) ne good

end DimensionGrowth.Fourier
