/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCurveResidueLevel
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilPerfectTowerRank

/-! The ordinary residue complex of the small integral model computes the first
finite derived fibre of the same model in compact-support cohomology. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

local notation "liftC" R:arg C:arg => ((ModuleCat.uliftFunctor.{1,0} R).mapHomologicalComplex (.up ℤ)).obj C

private def liftSpecializeModule {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars.{0,0,1} f).obj ((ModuleCat.uliftFunctor.{1,0} R).obj M) ≃ₗ[S]
      (ModuleCat.uliftFunctor.{1,0} S).obj ((ModuleCat.extendScalars.{0,0,0} f).obj M) := by
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)
  letI : Algebra R S := f.toAlgebra
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (by intro r x; rfl)
  change TensorProduct R N (ULift.{1} M) ≃ₗ[S] ULift.{1} (TensorProduct R N M)
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S N) ULift.moduleEquiv).trans ULift.moduleEquiv.symm

private def liftSpecializeComplex {R S : Type} [CommRing R] [Field S] (f : R →+* S)
    (C : CochainComplex (ModuleCat.{0} R) ℤ) :
    ((ModuleCat.extendScalars.{0,0,1} f).mapHomologicalComplex (.up ℤ)).obj (liftC R C) ≅
      liftC S (specializeComplex f C) := by
  apply HomologicalComplex.Hom.isoOfComponents (fun i ↦ (liftSpecializeModule f (C.X i)).toModuleIso)

/-- For a bounded complex of free modules, specializing termwise in the small
universe computes every cohomology module of derived specialization after lifting. -/
def finiteFreeSpecializeHomology {R S : Type} [CommRing R] [Field S] (f : R →+* S)
    (C : CochainComplex (ModuleCat.{0} R) ℤ) (free : ∀ i, Module.Free R (C.X i))
    (bounded : {i | ¬ IsZero (C.X i)}.Finite) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} S).obj ((specializeComplex f C).homology i) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{1} S) i).obj
        ((totalDerivedExtensionScalars.{0,0,1} f).functor.obj (DerivedCategory.Q.obj (liftC R C))) := by
  let U := ModuleCat.uliftFunctor.{1,0} S
  let V := ModuleCat.uliftFunctor.{1,0} R
  let P : CochainComplex (ModuleCat.{1} R) ℤ := liftC R C
  let D := totalDerivedExtensionScalars.{0,0,1} f
  let b := bounded.bddAbove.choose
  have hb := bounded.bddAbove.choose_spec
  have : P.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro j hj
    exact V.map_isZero (Classical.byContradiction fun h ↦ (not_le.mpr hj) (hb h))
  letI (j : ℤ) : Module.Free R (C.X j) := free j
  letI (j : ℤ) : Projective (P.X j) :=
    inferInstanceAs (Projective (ModuleCat.of R (ULift.{1} (C.X j))))
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_projective P b
  let B := ((ModuleCat.extendScalars.{0,0,1} f).mapHomologicalComplex (.up ℤ)).obj P
  exact (((specializeComplex f C).sc i).mapHomologyIso U).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℤ) i).mapIso (liftSpecializeComplex f C).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} S) i).app B).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso (asIso (D.comparison.app P)).symm

/-- The residue homology of the integral binary lattice, over its own residue
field, is the first finite level via the same field identification as its lisse sheaf. -/
def binaryIntegralFirstHomology (C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ)
    (free : ∀ i, Module.Free ℤ_[2] (C.X i)) (bounded : {i | ¬ IsZero (C.X i)}.Finite) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} (IsLocalRing.ResidueField ℤ_[2])).obj
      ((specializeComplex (IsLocalRing.residue ℤ_[2]) C).homology i) ≅
      (ModuleCat.restrictScalars (PadicInt.residueField (p := 2)).toRingHom).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod (2^1))) i).obj
          ((totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := 2) 1)).functor.obj
            (DerivedCategory.Q.obj (liftC ℤ_[2] C)))) := by
  let e := WeilDeformation.residueLevelRingIso 2
  have he : e = PadicInt.residueField (p := 2) := by
    have h : e.symm = (PadicInt.residueField (p := 2)).symm :=
      RingEquiv.toRingHom_injective (Subsingleton.elim _ _)
    exact congrArg RingEquiv.symm h
  let iso := Adjunction.leftAdjointUniq (ModuleCat.extendRestrictScalarsAdj.{1,0,0} e.symm.toRingHom)
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{0,0,1} e.symm).symm.toAdjunction
  exact finiteFreeSpecializeHomology _ C free bounded i ≪≫
    WeilDeformation.residueLevelHomologyIso 2 _ i ≪≫ iso.app _ ≪≫
    eqToIso (by rw [he]; rfl)

end DimensionGrowth.Fourier
