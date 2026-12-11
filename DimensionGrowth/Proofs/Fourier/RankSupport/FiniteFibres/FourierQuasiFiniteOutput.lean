/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineDirectImageSupport
import StacksFrontier.AlgebraicGeometry.FiniteFactorization.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.IndependenceCoefficientUniverse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorSingleObject

/-! Compact output of a quasi-finite map in the Fourier support argument.
The schematic closure in the finite Zariski main factorization controls the
dimension entering the affine direct-image bound. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (Λ : Type) [CommRing Λ] [Finite Λ]
    {X Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] [QuasiCompact g]
    (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [LocallyQuasiFinite f] [CompactSpace Y] [QuasiSeparatedSpace Y]
local notation "Sg" Z:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ Z) (0:ℤ)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i

/-- A quasi-finite separated map into a qcqs scheme admits a finite
compactification whose interior is dense. -/
theorem quasiFinite_denseFiniteCompactification :
    ∃ j : CompactificationOf (Over.mk f), IsFinite j.toBase ∧ DenseRange j.immersion.base := by
  obtain ⟨Z,u,p,hu,hqc,hp,h⟩ := Stacks.FiniteFactorization.exists_isOpenImmersion_isFinite_factorization f
  let q := u.imageι ≫ p
  let a : Over.mk f ⟶ Over.mk q := Over.homMk u.toImage ((Scheme.Hom.toImage_imageι_assoc u p).trans h.symm)
  let j : CompactificationOf (Over.mk f) :=
    ⟨StructuredArrow.mk a, inferInstanceAs (IsOpenImmersion u.toImage), inferInstanceAs (IsProper (u.imageι ≫ p))⟩
  exact ⟨j,inferInstanceAs (IsFinite (u.imageι ≫ p)),u.toImage.denseRange⟩

/-- For a source of dimension at most e, the compact direct image of a
single finite-coefficient sheaf along a quasi-finite separated map is in
degree zero and satisfies the upper support bound e, in any compactification. -/
theorem quasiFinite_compactSingle_bounds (j : CompactificationOf (Over.mk f))
    (A : EtaleModules.{0,0} Λ X) (e : ℕ) (dim : topologicalKrullDim X ≤ e) :
    let M := (derivedLowerShriek.{0,0} f j Λ).obj ((Sg X).obj A)
    M.IsGE 0 ∧ M.IsLE 0 ∧ etaleUpperSupport k Λ g M e := by
  intro M
  obtain ⟨c,fin,dense⟩ := quasiFinite_denseFiniteCompactification f
  let N := (Sg c.space).obj ((etaleModuleExtensionByZero.{0,0} Λ c.immersion).obj A)
  let D := etaleModuleDerivedDirectImage.{0,0} Λ c.toBase
  let a : M ≅ D.obj N := (derivedLowerShriekCompactificationIsoUniv f j c Λ).app
    ⟨(Sg X).obj A,isTorsionPlus_of_finite Λ X _⟩ ≪≫
    D.mapIso ((etaleModuleExtensionByZero.{0,0} Λ c.immersion).rightDerivedFunctorPlusObjSingleIso A)
  let b := a ≪≫ (etaleModuleDirectImage.{0,0} Λ c.toBase).rightDerivedFunctorPlusObjSingleIso _
  refine ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦
    (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i hi).of_iso ((H i).mapIso b)),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦
    (DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i hi).of_iso ((H i).mapIso b)), ?_⟩
  have small := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange k (c.toBase ≫ g) c.immersion dense).trans dim
  have upper : etaleUpperSupport k Λ (c.toBase ≫ g) N e := by
    intro i s n hn high
    have full := Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le k (c.toBase ≫ g) small
    have cap : residueTrdeg k (c.toBase ≫ g) (s.hom default) ≤ e :=
      (show s.hom default ∈ Scheme.trdegLESet k (c.toBase ≫ g) e from full.symm ▸ Set.mem_univ _)
    have ne : n ≤ e := by exact_mod_cast hn.trans cap
    exact (smallEtaleStalkAb s.hom).map_isZero ((etaleModuleForgetAb Λ _).map_isZero
      (DerivedCategory.Plus.isZero_homology_of_isLE N 0 i (by omega)))
  have out := affineDirectImage_upperSupport k Λ _ g c.toBase rfl N 0 e 0 inferInstance (by change N.IsLE 0; infer_instance) upper
  intro i s n hn high
  exact (out i s n hn high).of_iso (((etaleModuleForgetAb Λ Y) ⋙ smallEtaleStalkAb s.hom).mapIso ((H i).mapIso a))

end DimensionGrowth.Fourier
