/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.DescentResolutionQuasiIso
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianDerivedBaseChangeResolution

/-! The resolution maps used for specialization recover invertibility in every degree
from Stacks’ bounded-below derived base-change comparison on the original sheaf. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Stacks.Cohomology.BaseChange Stacks.DerivedIndexing
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]

local notation "E" => ComplexShape.embeddingUpNat
local notation "CC" F:arg => (F).mapHomologicalComplex (.up ℕ)
local notation "ZZ" F:arg => (F).mapHomologicalComplex (.up ℤ)
private def boundedResolution {X : A} (I : InjectiveResolution X) : CochainComplex.Plus A :=
  ⟨I.cochainComplex, 0, inferInstance⟩

private def singleIsoResolution {X : A} (I : InjectiveResolution X) :
    (DerivedCategory.Plus.singleFunctor A 0).obj X ≅
      DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj (boundedResolution I)) :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.singleFunctorIsoCompQ A 0).app X ≪≫
      asIso (DerivedCategory.Q.map I.ι') ≪≫ (DerivedCategory.quotientCompQhIso A).symm.app I.cochainComplex)

variable (T : A ⥤ B) (V : B ⥤ D) (U : A ⥤ C) (P : C ⥤ D)
  [T.Additive] [V.Additive] [U.Additive] [P.Additive]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (η : T ⋙ V ⟶ U ⋙ P)
  (e : V.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ V.rightDerivedFunctorPlus)

omit [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits U] [PreservesFiniteColimits U] in
private theorem extendedComparison (K : CochainComplex A ℕ) (L : CochainComplex C ℕ)
    (ψ : (CC U).obj K ⟶ L) :
    (η.mapHomologicalComplex (.up ℤ)).app (K.extend E) ≫
        (ZZ P).map ((mapExtendIso U E K).inv ≫ extendMap ψ E) =
      (mapExtendIso (T ⋙ V) E K).inv ≫
        extendMap ((η.mapHomologicalComplex (.up ℕ)).app K ≫ (CC P).map ψ) E ≫
        (mapExtendIso P E L).hom := by
  rw [Iso.eq_inv_comp]
  ext n
  by_cases hn : ∃ i, (E).f i = n
  · obtain ⟨i,hi⟩ := hn
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.map_comp, mapExtendIso_hom_f_eq _ E _ hi, mapExtendIso_inv_f_eq _ E _ hi,
      extendMap_f _ E hi, Category.assoc]
    have h := η.naturality (K.extendXIso E hi).inv
    slice_lhs 2 3 => rw [h]
    simp only [Functor.comp_map, Category.assoc, ← P.map_comp_assoc, ← U.map_comp, Iso.inv_hom_id,
      U.map_id, P.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  · push Not at hn
    exact (isZero_extend_X _ E n hn).eq_of_src _ _

omit [PreservesFiniteLimits V] [PreservesFiniteColimits V] in
/-- If the bounded-below derived comparison is invertible on a sheaf placed in degree zero,
then the comparison of its injective resolutions is a quasi-isomorphism. -/
private theorem complexComparison_quasiIso_of_derived (X : A)
    (h : IsIso ((derived T P V U η e).app ((DerivedCategory.Plus.singleFunctor A 0).obj X))) :
    QuasiIso (complexComparison T V U P η X) := by
  let I := InjectiveResolution.of X
  let J := InjectiveResolution.of (U.obj X)
  let ψ := resolutionLift (augmentation U X) J
  have hψ : QuasiIso ψ := lift_quasiIso _ _
  let K := boundedResolution I
  let L := boundedResolution J
  let χ : U.mapCochainComplexPlus.obj K ⟶ L :=
    ObjectProperty.homMk ((mapExtendIso U E I.cocomplex).inv ≫ extendMap ψ E)
  have hu : IsIso U.rightDerivedFunctorPlusUnith := exactUnit_isIso U
  have hχ : QuasiIso χ.hom := by
    have := (quasiIso_extendMap_iff ψ E).2 hψ
    change QuasiIso ((mapExtendIso U E I.cocomplex).inv ≫ extendMap ψ E)
    infer_instance
  have hh := (NatTrans.isIso_app_iff_of_iso _ (singleIsoResolution I)).mp h
  have hQ := isIso_Q_map_comp_of_isIso_derived T P V U η e K
    (fun i ↦ Functor.rightAcyclic_of_injective T (I.cochainComplex.X i)) L
    (fun i ↦ Functor.rightAcyclic_of_injective P (J.cochainComplex.X i)) χ hχ hh
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso D _).mp hQ
  change QuasiIso ((η.mapHomologicalComplex (.up ℤ)).app (I.cocomplex.extend E) ≫
    (ZZ P).map ((mapExtendIso U E I.cocomplex).inv ≫ extendMap ψ E)) at hq
  rw [extendedComparison T V U P η, quasiIso_iff_comp_left, quasiIso_iff_comp_right,
    quasiIso_extendMap_iff] at hq
  exact hq

/-- The derived isomorphism gives the actual degreewise base-change isomorphism at all degrees. -/
theorem deriveSquare_isIso_of_derived (X : A)
    (h : IsIso ((derived T P V U η e).app ((DerivedCategory.Plus.singleFunctor A 0).obj X))) (q : ℕ) :
    IsIso ((deriveSquare η q).app X) := by
  have := complexComparison_quasiIso_of_derived T V U P η e X h
  change IsIso ((pulledHomology T V X q).hom ≫ homologyMap (complexComparison T V U P η X) q ≫ _)
  infer_instance

end DimensionGrowth.EtaleBaseChange.DerivedComparison
