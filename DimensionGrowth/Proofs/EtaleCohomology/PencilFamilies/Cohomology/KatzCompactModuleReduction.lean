/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzCompactResidualReduction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! Reduction modulo two for the original small module-valued compact
groups used by Katz's pencil. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom EtaleSiteComparison Stacks.Cohomology.CoefficientLift
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)] {X U : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim X ≤ 1)
    (j : U ⟶ X) [IsOpenImmersion j] {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

include p dim in
/-- For any coefficient ring, vanishing of the original top compact
module at bounded binary exponent is equivalent to vanishing for its
actual quotient sheaf by two, even at singular parameters. -/
theorem compactModuleTwo_iff_residue (F : ModSheaf U R) (a : ℕ) (ann : 2^a • 𝟙 F = 0) :
    Subsingleton ((fourierCompactModuleFunctor j R 2).obj F) ↔
      Subsingleton ((fourierCompactModuleFunctor j R 2).obj (cokernel (2 • 𝟙 F))) := by
  let Z := extensionByZero j R
  let G := sheafCompose X.smallEtaleTopology (forget₂ (M) AddCommGrpCat.{0})
  let L := sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  have : Z.IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
  have : PreservesBinaryBiproducts Z := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : Z.Additive := Functor.additive_of_preservesBinaryBiproducts (F := Z)
  have : G.Additive := ⟨by intros; rfl⟩
  have : G.PreservesHomology := ((Functor.exact_tfae G).out 1 3).mp
    (fun C h ↦ EtaleLinearHom.shortExact_underlyingAbelian C h)
  have : PreservesFiniteColimits G := Functor.preservesFiniteColimits_of_preservesHomology G
  have : X.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} :=
    (smallEtaleCoefficientLiftProperties X).1
  have : PreservesFiniteColimits L := uliftSheafCompose_preservesFiniteColimits.{0,1} _
  have : L.Additive := ⟨by intros; rfl⟩
  let J := Z ⋙ G ⋙ L
  let H := Sheaf.functorH.{1} X.smallEtaleTopology 2
  let lift (V : ModSheaf U R) : ((fourierCompactModuleFunctor j R 2).obj V) ≃+ (H.obj (J.obj V)) :=
    smallEtaleClassLift (underlyingAbelian (Z.obj V)) 2
  let t := 2 • 𝟙 F
  have eq : J.map t = 2 • 𝟙 (J.obj F) := by simp only [t,J.map_nsmul,J.map_id]
  let c := PreservesCokernel.iso J t ≪≫ cokernelIsoOfEq eq
  let b := (lift (cokernel t)).trans (H.mapIso c).addCommGroupIsoToAddEquiv
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have iff := topCohomology_iff_residue (fourierSeparableCurve_binaryPowerBound p dim a)
    (J.obj F) (coefficientAnnihilator_map J ann)
  constructor
  · intro zero
    have h : Subsingleton (H.obj (J.obj F)) := (lift F).surjective.subsingleton
    have : Subsingleton (H.obj (cokernel (2 • 𝟙 (J.obj F)))) := iff.mp h
    exact b.injective.subsingleton
  · intro zero
    have h : Subsingleton (H.obj (cokernel (2 • 𝟙 (J.obj F)))) := b.surjective.subsingleton
    have : Subsingleton (H.obj (J.obj F)) := iff.mpr h
    exact (lift F).injective.subsingleton

end DimensionGrowth.Katz
