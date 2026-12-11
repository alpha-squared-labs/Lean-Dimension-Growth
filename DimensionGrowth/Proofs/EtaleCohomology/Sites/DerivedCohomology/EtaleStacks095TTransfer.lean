/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksProperBaseChangeTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleUnboundedBaseChangeResolution
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeCommutation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedFibreBaseChangeComposition
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeCoefficients
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition

/-! Transport the abelian proper base-change property of Tag 095T to the actual higher direct
image maps of module sheaves over the project’s coefficient ring. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Cohomology.BaseChange Stacks.DerivedIndexing HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
variable {S T X W : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S) (a : W ⟶ X) (b : W ⟶ T) (w : a ≫ f = b ≫ g)
local notation "Big" => AddCommGrpCat.{1}

local notation "pull" z:arg => smallEtalePullbackAb z
local notation "push" z:arg => smallEtalePushforwardAb z
local notation "β" => smallEtaleBaseChangeAb g f b a w.symm
local notation "E" => ComplexShape.embeddingUpNat

set_option maxHeartbeats 600000 in
/-- The unbounded Stacks comparison on a sheaf in degree zero implies the bounded-below comparison
on the same sheaf. Both maps are compared on injective resolutions through their ordinary mates. -/
theorem stacksPlus_isIso_of_unbounded (F : Sheaf X.smallEtaleTopology Big)
    (h : IsIso ((etaleAbelianDerivedBaseChange.{0,0} f g a b w).app
      ((DerivedCategory.singleFunctor _ 0).obj F))) :
    IsIso ((smallEtaleDerivedBaseChangeAb g f b a w.symm).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  let I := injectiveResolution F
  let J := InjectiveResolution.of ((pull a).obj F)
  let α := (singleMapHomologicalComplex (pull a) (.up ℕ) 0).inv.app F ≫
    ((pull a).mapHomologicalComplex (.up ℕ)).map I.ι
  have hα : QuasiIso α := by
    exact quasiIso_comp (hφ := inferInstance)
      (hφ' := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι (pull a)) _ _
  let ψ := resolutionLift α J
  have hψ : QuasiIso ψ := lift_quasiIso _ _
  let χ := (mapExtendIso (pull a) E I.cocomplex).inv ≫ extendMap ψ E
  have hχ : QuasiIso χ := by
    have := (quasiIso_extendMap_iff ψ E).2 hψ
    dsimp only [χ]
    infer_instance
  have hs := Stacks.Cohomology.BaseChange.exactUnit_isIso (pull g)
  apply isIso_derived_app_single_of_quasiIso (push f) (push b) (pull g) (pull a) (β)
    (asIso (pull g).rightDerivedFunctorPlusUnith) F J χ hχ
  let K := I.cochainComplex
  let L := J.cochainComplex
  have hi := (NatTrans.isIso_app_iff_of_iso _
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app F ≪≫
        asIso (DerivedCategory.Q.map I.ι') ≪≫ (DerivedCategory.quotientCompQhIso _).symm.app K)).1 h
  exact resolutionComparison_quasiIso_of_unbounded.{0,0} f g a b w (pull g) (pull a)
    (smallEtalePullbackAbIsoEtaleAbelianInverseImage g) (smallEtalePullbackAbIsoEtaleAbelianInverseImage a) (β)
    (smallEtaleBaseChangeAb_eq_etaleAbelianBaseChange g f b a w.symm) K ⟨0, inferInstance⟩
    (fun n => Functor.rightAcyclic_of_injective _ (I.cochainComplex.X n)) L ⟨0, inferInstance⟩
    (fun n => Functor.rightAcyclic_of_injective _ (J.cochainComplex.X n)) χ hχ hi

attribute [local instance] coeffSheaf
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "D" => forget₂ M AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}
local notation "liftAt" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (D)

/-- The unbounded cohomology base-change property used in Tag 095T implies invertibility
of the original module comparison map in every degree at each torsion coefficient sheaf. -/
theorem higher_isIso_of_stacks095T (sq : IsPullback a b f g)
    (hf : CohomologyCommutesWithBaseChange.{0,0} f) (F : Sheaf X.smallEtaleTopology M)
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology ((liftAt X).obj F)) (q : ℕ) :
    IsIso (higher f g a b sq.w F q) :=
  higher_isIso_of_stacksPlus f g a b sq.w F
    (stacksPlus_isIso_of_unbounded f g a b sq.w _ (hf g a b sq _ hF)) q

/-- An annihilator of the sheaf suffices, including each finite precision over an ℓ-adic ring. -/
theorem higher_isIso_of_stacks095T_of_annihilator (sq : IsPullback a b f g)
    (hf : CohomologyCommutesWithBaseChange.{0,0} f) (F : Sheaf X.smallEtaleTopology M)
    (m : ℕ) (hm : 0 < m) (ann : m • 𝟙 F = 0) (q : ℕ) :
    IsIso (higher f g a b sq.w F q) :=
  higher_isIso_of_stacks095T f g a b sq hf F (coefficientAnnihilator_liftedTorsion F m hm ann) q

end DimensionGrowth.EtaleBaseChange
