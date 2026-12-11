/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteProjectionTorsion
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
public import StacksFrontier.CategoryTheory.Sites.LocallyBijectiveUniverse

/-! Finite maps do not increase étale cohomological dimension.  The finite
direct image comparison and the torsion condition use the same abelian
sheaves in the upper coefficient universe. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable {Y X : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
local notation "D" => (etaleBaseChange f).sheafPushforwardContinuous Ab X.smallEtaleTopology Y.smallEtaleTopology
local instance (S : Scheme.{0}) : S.smallEtaleTopology.WEqualsLocallyBijective Ab :=
  wEqualsLocallyBijective_addCommGrpCat_of_essentiallySmall.{1,1,0} _

/-- Finite direct image gives an isomorphism on the ordinary cohomology
of arbitrary sheaves in the universe of Stacks 0F0Q. -/
def fourierFiniteProjection_cohomology (F : Sheaf Y.smallEtaleTopology Ab) (q : ℕ) :
    Sheaf.H.{1} ((D).obj F) q ≃+ Sheaf.H.{1} F q := by
  let L := etaleAbelianInverseImage.{0,0} f
  let adj : L ⊣ D := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (etaleBaseChange f) Ab X.smallEtaleTopology Y.smallEtaleTopology
  have : (D).PreservesEpimorphisms := ⟨fun m epi ↦
    (Sheaf.isLocallySurjective_iff_epi' (φ := (D).map m)).mp
      (finiteDirectImage_isLocallySurjective f (EtaleBaseChange.finite_coverLiftNeighborhoods f) m
        ((Sheaf.isLocallySurjective_iff_epi' (φ := m)).mpr epi))⟩
  have : PreservesLimitsOfSize.{0,0} (D) := adj.rightAdjoint_preservesLimits
  have : (D).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  have : PreservesFiniteColimits (D) := Functor.preservesFiniteColimits_of_preservesHomology _
  have : PreservesColimitsOfSize.{0,0} L := adj.leftAdjoint_preservesColimits
  have : L.Additive := adj.left_adjoint_additive
  have : (D).Additive := ⟨rfl⟩
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let A := (constantSheaf X.smallEtaleTopology Ab).obj Z
  let i := (etaleAbelianInverseImageConstantIso.{0,0} f).app Z
  exact (adj.extEquiv (X := A) (Y := F) (n := q)).symm.trans
    ((((Abelian.extFunctor.{1} q).mapIso i.op).app F).symm.addCommGroupIsoToAddEquiv)

include f in
/-- Finite maps compare the absolute cohomological dimensions of source
and target on all locally torsion abelian sheaves. -/
theorem fourierFiniteProjection_cohomologicalDimension [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    Y.etaleCohomologicalDimension ≤ X.etaleCohomologicalDimension := by
  apply Y.etaleCohomologicalDimension_le
  intro F torsion q high
  have bound := X.isEtaleCohomologyBound_etaleCohomologicalDimension _
    (fourierTorsion_directImage f F torsion) q high
  exact (fourierFiniteProjection_cohomology f F q).toEquiv.subsingleton_congr.mp bound

end DimensionGrowth
