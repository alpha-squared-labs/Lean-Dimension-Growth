/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification

/-! A functorial sheafification model for higher direct images on the
closed free line, retaining morphisms of the coefficient sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "J" X:arg => Scheme.smallEtaleTopology X
local notation "U" X:arg => sheafToPresheaf (J X) Ab

private def resolutionPresheafComparison {X : Scheme.{0}} {F : Sheaf (J X) Ab}
    (I : InjectiveResolution F) (n : ℕ) :
    I.presheafComplex.homology n ≅ F.cohomologyPresheaf n :=
  Sheaf.H'.homologyIsoCohomologyPresheaf (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀ I.cocomplex_exactAt_succ
    (fun _ j d ↦ Abelian.Ext.subsingleton_of_injective _ (I.cocomplex.X j) d) n

/-- Deriving the underlying presheaf gives the Ext cohomology presheaf,
naturally for all coefficient maps. -/
@[no_expose] def etaleCohomologyPresheafComparison (X : Scheme.{0}) (n : ℕ) :
    (U X).rightDerived n ≅ Sheaf.cohomologyPresheafFunctor (J X) n := by
  let I (F : Sheaf (J X) Ab) := InjectiveResolution.of F
  refine NatIso.ofComponents (fun F ↦ (I F).isoRightDerivedObj (U X) n ≪≫
    resolutionPresheafComparison (I F) n) ?_
  intro F G f
  let t := InjectiveResolution.desc f (I G) (I F)
  have ht := InjectiveResolution.desc_commutes_zero f (I G) (I F)
  have step := Sheaf.H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom ((I F).ι.f 0)
    (I F).ι_f_zero_comp_complex_d (I F).exact₀ (I F).cocomplex_exactAt_succ
    (fun _ j d ↦ Abelian.Ext.subsingleton_of_injective _ ((I F).cocomplex.X j) d) n
    ((I G).ι.f 0) (I G).ι_f_zero_comp_complex_d (I G).exact₀ (I G).cocomplex_exactAt_succ
    (fun _ j d ↦ Abelian.Ext.subsingleton_of_injective _ ((I G).cocomplex.X j) d)
    (φ := f) (ψ := t) ht
  dsimp only [Iso.trans_hom]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f (I F) (I G) t ht,
    Category.assoc]
  exact congrArg (fun u ↦ ((I F).isoRightDerivedObj (U X) n).hom ≫ u) step

variable {X S : Scheme.{0}} (p : X ⟶ S)
local notation "W" => (Functor.whiskeringLeft S.Etaleᵒᵖ X.Etaleᵒᵖ Ab).obj (etaleBaseChange p).op

/-- The actual higher étale direct image is the sheafification of the
objectwise cohomology of the inverse images of the parameter tests. -/
def etaleHigherCohomologyPresheafComparison (n : ℕ) :
    (abelianEtalePush p).rightDerived n ≅
      Sheaf.cohomologyPresheafFunctor (J X) n ⋙ (W) ⋙ presheafToSheaf (J S) Ab := by
  letI : (W).PreservesHomology := Functor.preservesHomologyOfExact _
  let a := Stacks.Cohomology.SheafifiedHigherDirectImage.rightDerivedPushforwardIso
    («J» := J S) (K := J X) Ab (etaleBaseChange p) n
  let b := Functor.rightDerivedCompIso (U X) (W) n
  exact a ≪≫ Functor.isoWhiskerRight (b ≪≫
    Functor.isoWhiskerRight (etaleCohomologyPresheafComparison X n) (W)) _ ≪≫ Functor.associator _ _ _

end DimensionGrowth.EndpointOrthogonality
