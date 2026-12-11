/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightZeroCharacterTower
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBaseChangedCompactRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericEmptySource

/-! The strict-negative generic dimension at the bottom of the support
induction gives a single empty inverse image and hence zero compact rows
of the original precision diagrams in every degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X S : Scheme.{0}} [IsIntegral S] [IsNormal S] [IsNoetherian S] (g : X ⟶ S)
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g] (J : CompactificationOf (Over.mk g))
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
    (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" i:arg => D ⋙ lowerShriekHomology (O) g J (i)

include tors in
/-- On the original generic-empty compact family, one nonempty affine
open gives the zero order representation at every mark and in all degrees. -/
theorem genericEmpty_compactOrderRows (bound : topologicalKrullDim (g.fiber (genericPoint S)) < 0) :
    ∃ W : S.Opens, IsAffineOpen W ∧ genericPoint S ∈ W ∧
      (∀ i : ℤ, IsZero ((row i) ⋙ etaleModuleInverseImage (O) W.ι)) ∧
      ∀ [IrreducibleSpace W.toScheme] (x : GeometricPoint W.toScheme) (i : ℤ), finiteRealizableOnOpen ι ψ f (row i) W x := by
  obtain ⟨W,aff,mem,empty⟩ := exists_affineOpen_emptySource_of_genericDim_lt_zero g bound
  have : IsLocallyNoetherian S := @IsNoetherian.toIsLocallyNoetherian S inferInstance
  have : TopologicalSpace.NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian W.toScheme := ⟨⟩
  let U := g ⁻¹ᵁ W
  let h := g ∣_ W
  let sq := (isPullback_morphismRestrict g W).flip
  let L := J.baseChange sq
  have zero (i : ℤ) : IsZero ((row i) ⋙ etaleModuleInverseImage (O) W.ι) := by
    let e := compactRow_arbitraryBaseChangeIso sq J L D tors i
    exact Functor.isZero _ fun t ↦ ((lowerShriekHomology (O) h L i).map_isZero
      (isZero_etaleModules_of_isEmpty (O) U.toScheme ((etaleModuleInverseImage (O) U.ι).obj (D.obj t)))).of_iso (e.app t).symm
  refine ⟨W,aff,mem,zero,?_⟩
  intro ir x i
  exact zeroCharacterTower_realizable ι ψ isGeometricallyUnibranch_of_isNormal x (W.ι ≫ f) _
    ((Functor.isZero_iff _).mp (zero i))

end DimensionGrowth.Deligne
