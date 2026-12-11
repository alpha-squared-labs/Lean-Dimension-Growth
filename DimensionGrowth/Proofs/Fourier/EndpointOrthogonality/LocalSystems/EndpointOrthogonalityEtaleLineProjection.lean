/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleLineEvaluation
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients

/-! Projection through every small-étale higher direct image for a
rank-one locally free module on the base. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{0}} {R : Type} [CommRing R]

def cancelLineTensor {C : Type*} [Category* C] [MonoidalCategory C] {A B : C}
    (e : B ⊗ A ≅ 𝟙_ C) : tensorLeft A ⋙ tensorLeft B ≅ 𝟭 C :=
  (tensorLeftTensor B A).symm ≪≫ (tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C

/-- Tensoring by a locally free line is an equivalence, with inverse
given by its sheaf of linear forms. -/
def etaleLineTensorEquivalence (G : ModSheaf S R) (hG : IsEtaleModuleLine G) :
    ModSheaf S R ≌ ModSheaf S R :=
  let D := linearHomSheaf G (𝟙_ _)
  let e := etaleLineDualEvaluation G hG
  CategoryTheory.Equivalence.mk (tensorLeft G) (tensorLeft D) (cancelLineTensor e).symm
    (cancelLineTensor ((β_ G D) ≪≫ e))

variable (p : X ⟶ S) (G : ModSheaf S R) (hG : IsEtaleModuleLine G)
local notation "pb" => arithmeticPullback p (ModuleCat.{0} R)
local notation "pf" => push p R

private def pullTensorLine : tensorLeft G ⋙ (pb) ≅ (pb) ⋙ tensorLeft ((pb).obj G) :=
  NatIso.ofComponents (fun A ↦
    letI := pullbackTensor_isIso p G A
    asIso (Functor.OplaxMonoidal.δ (pb) G A)) (fun f ↦ (Functor.OplaxMonoidal.δ_natural_right (pb) G f).symm)

private def etaleLinePushIso : (pf) ⋙ tensorLeft G ≅ tensorLeft ((pb).obj G) ⋙ (pf) := by
  let Y := etaleLineTensorEquivalence G hG
  let H := etaleLineTensorEquivalence ((pb).obj G) (arithmeticPullback_locallyConstant _ p G hG)
  let s : Y.functor ⋙ (pb) ≅ (pb) ⋙ H.functor := pullTensorLine p G
  let c : Y.functor ⋙ ((pb) ⋙ H.inverse) ≅ pb := s.compInverseIso (H := H)
  let b : (pb) ⋙ H.inverse ≅ Y.inverse ⋙ (pb) := c.isoInverseComp (G := Y)
  let adj := (etaleBaseChange p).sheafAdjunctionContinuous (ModuleCat.{0} R) S.smallEtaleTopology X.smallEtaleTopology
  exact conjugateIsoEquiv (Y.symm.toAdjunction.comp adj) (adj.comp H.symm.toAdjunction) b

/-- Projection formula over the original coefficient ring, in all degrees,
without a global choice of a generator for the coefficient line. -/
@[no_expose] def etaleLineHigherProjection (d : ℕ) :
    (pf).rightDerived d ⋙ tensorLeft G ≅ tensorLeft ((pb).obj G) ⋙ (pf).rightDerived d := by
  let Y := etaleLineTensorEquivalence G hG
  let H := etaleLineTensorEquivalence ((pb).obj G) (arithmeticPullback_locallyConstant _ p G hG)
  letI : Y.functor.IsLeftAdjoint := Y.toAdjunction.isLeftAdjoint
  letI : H.functor.IsLeftAdjoint := H.toAdjunction.isLeftAdjoint
  letI : Y.functor.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  letI : H.functor.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  letI : Y.functor.Additive := Functor.additive_of_preserves_binary_products _
  letI : H.functor.Additive := Functor.additive_of_preserves_binary_products _
  let e : (pf) ⋙ Y.functor ≅ H.functor ⋙ (pf) := etaleLinePushIso p G hG
  have := etaleDirectImage_rightAdjoint p (ModuleCat.{0} R)
  have := DerivedComparison.deriveSquare_isIso_of_acyclic (pf) Y.functor H.functor (pf) e (by
    intro I _ n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (pf).isZero_rightDerived_obj_injective_succ n (H.functor.obj I)) d
  exact asIso (DerivedComparison.deriveSquare e.hom d)

/-- If the top direct image of the constant coefficient line is constant
of rank one, the top direct image of the pulled-back local line is the
original line. -/
@[no_expose] def etaleLineHigherOfConstant (d : ℕ)
    (top : ((pf).rightDerived d).obj (𝟙_ (ModSheaf X R)) ≅ 𝟙_ (ModSheaf S R)) :
    ((pf).rightDerived d).obj ((pb).obj G) ≅ G :=
  ((pf).rightDerived d).mapIso (ρ_ ((pb).obj G)).symm ≪≫
    ((etaleLineHigherProjection p G hG d).app (𝟙_ _)).symm ≪≫
    (tensorLeft G).mapIso top ≪≫ ρ_ G

end DimensionGrowth.EndpointOrthogonality
