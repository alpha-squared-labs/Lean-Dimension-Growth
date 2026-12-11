/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLinePermutationExcision
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentPermutationImage

/-! Permutation coefficients of a finite étale cover of a principal open
of the affine line, with no connectedness assumption on the cover. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleSiteComparison
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{0}

/-- The extension by zero of the binary permutation module, including a
disconnected or empty covering, is acyclic in degrees at least two. -/
theorem fourierAffineLine_finiteCoverPermutationHigher {K : Type} [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] (D : Polynomial K) (nz : D ≠ 0) (V : (parameterOpen D).Etale)
    [IsFinite V.hom] (a d : ℕ) :
    let R := ZMod (2^a)
    let G := underlyingAbelian (coverPermutationSheaf R V)
    let L := sheafCompose (parameterOpen D).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D)).obj
      (L.obj G)) (d+2)) := by
  classical
  let R := ZMod (2^a)
  let A := CommRingCat.of (Localization.Away D)
  have : IsDomain (Localization.Away D) := Localization.Away.isDomain nz
  have : Etale V.hom := V.prop
  let C := parameterCoverComponents (V := V.left) D nz V.hom
  let W := C.sitePiece V
  have : Finite C.ι := C.finite
  let P := fun i ↦ coverPermutationSheaf R (W i)
  let L := sheafCompose (parameterOpen D).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  let E := Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D)
  let H := Sheaf.functorH.{1,1,0,1} (Spec (.of (Polynomial K))).smallEtaleTopology (d+2)
  let fgt := sheafCompose (parameterOpen D).smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab)
  let T := fgt ⋙ L ⋙ E ⋙ H
  have : fgt.Additive := fgt.additive_of_preserves_binary_products
  have : L.Additive := L.additive_of_preserves_binary_products
  have := Stacks.EtaleCohomology.extensionByZero_exact.{0,0} (parameterInclusion D)
  have : E.Additive := E.additive_of_preserves_binary_products
  have van (i : C.ι) : Subsingleton (T.obj (P i)) := by
    have : IsIntegral (W i).left := C.integral i
    have : IsFinite (W i).hom := C.isFinite i
    have : Etale (W i).hom := (W i).prop
    let sheets := C.pidSheetEnumeration A V i
    let eq := permutationSchemeDirectImageIso (W i) R sheets.surj sheets.sheet sheets.enum
    let Q := L.obj (fgt.obj (P i))
    have := Stacks.EtaleCohomology.isIso_extensionByZeroAdj_unit.{0,0} (parameterInclusion D)
    let unitIso := asIso ((Stacks.EtaleCohomology.extensionByZeroAdj.{0,0} (parameterInclusion D)).unit.app Q)
    exact fourierAffineLine_largePermutationHigher (V := (W i).left) D nz (W i).hom (E.obj Q) a
      (unitIso.symm ≪≫ (fgt ⋙ L).mapIso eq) d
  have : HasFiniteBiproducts (Sheaf (parameterOpen D).smallEtaleTopology (ModuleCat.{0} R)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let dec := T.mapIso (C.permutationBiproduct R V) ≪≫ T.mapBiproduct P ≪≫ AddCommGrpCat.biproductIsoPi _
  refine ⟨fun x y ↦ dec.addCommGroupIsoToAddEquiv.injective ?_⟩
  exact funext fun i ↦ (van i).elim _ _

end DimensionGrowth
