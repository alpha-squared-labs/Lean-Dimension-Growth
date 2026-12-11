/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzCompactModuleReduction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveCutLevels

/-! Passing from an arithmetic coefficient quotient to top compact
vanishing after pullback to the geometric curve. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem geometricCompactTwo_of_residue {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {X Y U : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim X ≤ 1)
    (j : U ⟶ X) [IsOpenImmersion j] (f : U ⟶ Y) {R S : Type} [CommRing R] [CommRing S]
    (q : R →+* S) (F : ModSheaf Y R) (G : ModSheaf Y S) (c : cokernel (2 • 𝟙 F) ≅ (restrictCoeff Y q).obj G)
    (a : ℕ) (ann : (2:R)^a = 0)
    (zero : Subsingleton ((fourierCompactModuleFunctor j S 2).obj ((arithmeticPullback f (ModuleCat.{0} S)).obj G))) :
    Subsingleton ((fourierCompactModuleFunctor j R 2).obj ((arithmeticPullback f (ModuleCat.{0} R)).obj F)) := by
  let A := arithmeticPullback f (ModuleCat.{0} R)
  let B := arithmeticPullback f (ModuleCat.{0} S)
  let H := fourierCompactModuleFunctor j R 2
  have : A.IsLeftAdjoint := ((etaleBaseChange f).sheafAdjunctionContinuous (ModuleCat.{0} R)
    Y.smallEtaleTopology U.smallEtaleTopology).isLeftAdjoint
  have : PreservesBinaryBiproducts A := preservesBinaryBiproducts_of_preservesBinaryCoproducts A
  have : A.Additive := Functor.additive_of_preservesBinaryBiproducts A
  have eq : A.map (2 • 𝟙 F) = 2 • 𝟙 (A.obj F) := by rw [A.map_nsmul,A.map_id]
  let b : cokernel (2 • 𝟙 (A.obj F)) ≅ (restrictCoeff U q).obj (B.obj G) :=
    (cokernelIsoOfEq eq).symm ≪≫ (PreservesCokernel.iso A (2 • 𝟙 F)).symm ≪≫
      A.mapIso c ≪≫ (fourierPullbackRestrictCoeff q f).app G
  let e := H.mapIso b ≪≫ fourierCompactModule_restrictScalars j q (B.obj G) 2
  exact (compactModuleTwo_iff_residue p dim j (A.obj F) a
    (coefficientAnnihilator_of_ring _ (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ann))).mpr
      (@Function.Injective.subsingleton _ _ _ e.toLinearEquiv.injective zero)

end DimensionGrowth.Katz
