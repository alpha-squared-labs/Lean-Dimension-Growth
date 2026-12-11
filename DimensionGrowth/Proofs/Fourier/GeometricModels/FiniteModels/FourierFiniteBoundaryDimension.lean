/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactBoundaryDimension
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricSectionsExact

/-! Ordinary étale cohomological dimension of the entire finite boundary,
including nonreduced schemes, with the coefficient universe used by Stacks. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Surjective étale covers split on a finite geometric fibre. Consequently
its ordinary étale cohomological dimension is zero, for all torsion sheaves. -/
theorem fourierFiniteGeometric_cohomologicalDimension {K : Type} [Field K] [IsSepClosed K]
    {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (f : Y ⟶ Spec (.of K))
    [IsFinite f] : Y.etaleCohomologicalDimension = 0 := by
  let Ab := AddCommGrpCat.{1}
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let T := (constantSheaf Y.smallEtaleTopology Ab).obj Z
  let d := (sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))
  have : d.PreservesEpimorphisms := ⟨fun h _ ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
    (finiteGeometricSections_surjective_univ K f h)⟩
  let ter : IsTerminal (baseObject Y) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  have : Projective T := (constantSheafAdj Y.smallEtaleTopology Ab ter).map_projective Z inferInstance
  apply le_antisymm _ (by exact zero_le)
  apply Y.etaleCohomologicalDimension_le
  intro F _ q hq
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by intro h; simp [h] at hq)
  exact Abelian.Ext.subsingleton_of_projective T F n

/-- The dimension input of `Claim.fourierSupport` for all zero-dimensional finite-type
boundaries over any separably closed field. -/
theorem fourierFiniteTypeDimensionBound_zero (K : Type) [Field K] [IsSepClosed K] :
    FourierFiniteTypeDimensionBound K 0 := by
  intro Y f _ _ _ dim
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyArtinian Y := .of_topologicalKrullDim_le_zero (by simpa using dim)
  have : LocallyQuasiFinite f := locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
    fun _ ↦ isDiscrete_iff_discreteTopology.mpr inferInstance
  have : IsFinite f := .of_locallyQuasiFinite f
  rw [fourierFiniteGeometric_cohomologicalDimension f]
  exact zero_le

end DimensionGrowth
