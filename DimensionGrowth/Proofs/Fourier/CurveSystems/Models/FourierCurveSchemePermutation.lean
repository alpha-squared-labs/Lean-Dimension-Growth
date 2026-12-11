/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveOddCoverDescent

/-! The constant graded piece in the odd-cover argument, expressed on the
small étale site of the covering scheme at the coefficient size of Stacks 0A3R. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleSiteComparison
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab₀" => AddCommGrpCat.{0}
local notation "Ab₁" => AddCommGrpCat.{1}

/-- Lifting the represented permutation module gives the actual finite direct
image of the large constant abelian sheaf on the covering scheme. -/
def fourierFiniteCover_constantDirectImageIso {S : Scheme.{0}} (V : S.Etale) [IsFinite V.hom]
    {T : S.Etale} {I : Type} [Fintype I] (surj : Function.Surjective T.hom)
    (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet) (R : Type) [CommRing R] :
    (sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj
      (underlyingAbelian (coverPermutationSheaf R V)) ≅
    (Stacks.EtaleCohomology.etaleAbelianDirectImage.{0,0} V.hom).obj
      ((constantSheaf V.left.smallEtaleTopology Ab₁).obj (AddCommGrpCat.of (ULift.{1} R))) := by
  let J := V.left.smallEtaleTopology
  let P := Stacks.EtaleCohomology.etaleAbelianDirectImage.{0,0} V.hom
  let fgt := sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab₀)
  let L := sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  let LV := sheafCompose J AddCommGrpCat.uliftFunctor.{1,0}
  have : J.PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} :=
    (smallEtaleCoefficientLiftProperties V.left).1
  let c : (constantSheaf J Ab₁).obj (AddCommGrpCat.of (ULift.{1} R)) ≅
      LV.obj ((constantSheaf J Ab₀).obj (AddCommGrpCat.of R)) :=
    (sheafComposeNatIso J AddCommGrpCat.uliftFunctor.{1,0}
      (sheafificationAdjunction J Ab₀) (sheafificationAdjunction J Ab₁)).app
        ((Functor.const V.left.Etaleᵒᵖ).obj (AddCommGrpCat.of R))
  exact (fgt ⋙ L).mapIso (permutationSchemeDirectImageIso V R surj sheet enum) ≪≫
    P.mapIso (LV.mapIso (constantUnderlyingAbelian (X := V.left) (ModuleCat.of R R)) ≪≫ c.symm)

/-- Every constant-rank finite étale cover, possibly disconnected, satisfies
the critical affine-line vanishing for its actual large constant direct image. -/
theorem fourierAffineLine_schemeConstantHigher {K : Type} [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] (D : Polynomial K) (nz : D ≠ 0) {Y : Scheme.{0}} (f : Y ⟶ parameterOpen D)
    [IsFinite f] [Etale f] (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f n]
    (a d : ℕ) :
    let C := (constantSheaf Y.smallEtaleTopology Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod (2^a))))
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D)).obj
      ((Stacks.EtaleCohomology.etaleAbelianDirectImage.{0,0} f).obj C)) (d+2)) := by
  have : Nontrivial (Localization.Away D) := (Localization.Away.isDomain nz).toNontrivial
  let V : (parameterOpen D).Etale := ⟨Over.mk f, inferInstanceAs (Etale f)⟩
  have : IsFinite V.hom := ‹IsFinite f›
  obtain ⟨T, _, surj, sheet, enum⟩ := fourierFiniteEtale_rankSheets V n
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f n).mp inferInstance)
  let H := Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D) ⋙
    Sheaf.functorH.{1} (Spec (.of (Polynomial K))).smallEtaleTopology (d+2)
  let e := (H.mapIso (fourierFiniteCover_constantDirectImageIso V surj sheet enum (ZMod (2^a)))).addCommGroupIsoToAddEquiv
  have van := fourierAffineLine_finiteCoverPermutationHigher D nz V a d
  exact ⟨fun x y ↦ e.symm.injective (van.elim _ _)⟩

end DimensionGrowth
