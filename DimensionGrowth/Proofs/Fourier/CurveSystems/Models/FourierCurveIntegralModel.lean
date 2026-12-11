/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTower
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.RingTheory.LocalRing.Module

/-! A single bounded finite free integral complex for the compact cohomology of a
continuous binary-adic representation of the actual étale fundamental group. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.EtaleCohomology
open Stacks.InverseSystem StacksDraft.Perfect CochainComplex.DerivedExtensionScalars Module
open scoped TensorProduct
namespace DimensionGrowth.Fourier

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem smallFreeComplex (P : CochainComplex (ModuleCat.{1} ℤ_[2]) ℤ)
    (finite : ∀ i, Module.Finite ℤ_[2] (P.X i)) (proj : ∀ i, Module.Projective ℤ_[2] (P.X i)) :
    ∃ C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ,
      (∀ i, Module.Free ℤ_[2] (C.X i)) ∧ (∀ i, Module.Finite ℤ_[2] (C.X i)) ∧
      Nonempty (((ModuleCat.uliftFunctor.{1,0} ℤ_[2]).mapHomologicalComplex _).obj C ≅ P) := by
  let := finite
  let := proj
  let free (i : ℤ) : Module.Free ℤ_[2] (P.X i) := Module.free_of_flat_of_isLocalRing
  let U := ModuleCat.uliftFunctor.{1,0} ℤ_[2]
  let A (i : ℤ) := ModuleCat.of.{0} ℤ_[2] (Fin (finrank ℤ_[2] (P.X i)) → ℤ_[2])
  let e (i : ℤ) : U.obj (A i) ≅ P.X i :=
    (ULift.moduleEquiv.trans (Module.finBasis ℤ_[2] (P.X i)).equivFun.symm).toModuleIso
  let C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ :=
    { X := A
      d := fun i j ↦ U.preimage ((e i).hom ≫ P.d i j ≫ (e j).inv)
      shape := fun i j h ↦ U.map_injective (by simp [P.shape i j h])
      d_comp_d' := fun i j k _ _ ↦ U.map_injective (by simp) }
  refine ⟨C,fun i ↦ inferInstanceAs (Module.Free ℤ_[2] (Fin _ → ℤ_[2])),
    fun i ↦ inferInstanceAs (Module.Finite ℤ_[2] (Fin _ → ℤ_[2])),?_⟩
  exact ⟨HomologicalComplex.Hom.isoOfComponents e (fun i j _ ↦ by
    change _ = U.map (U.preimage _) ≫ _
    simp)⟩


local notation "liftC" C => ((ModuleCat.uliftFunctor.{1,0} ℤ_[2]).mapHomologicalComplex _).obj C

private theorem smallPerfectTowerModel (T : PerfectTower.{1} 2) :
    ∃ C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ,
      (∀ i, Module.Free ℤ_[2] (C.X i)) ∧ (∀ i, Module.Finite ℤ_[2] (C.X i)) ∧
      {i | ¬ IsZero (C.X i)}.Finite ∧
      (∀ n, Nonempty ((totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := 2) (n+1))).functor.obj
        (DerivedCategory.Q.obj (liftC C)) ≅ T.obj n)) ∧
      ∀ i, Nonempty ((C.homology i) ≃ₗ[ℤ_[2]] limitCohomology T i) := by
  obtain ⟨L,perfect,cohom,levels⟩ := Marmon.perfectTower_integralModel T
  obtain ⟨P,a,b,lower,upper,finite,projective,⟨model⟩⟩ := perfect
  obtain ⟨C,free,smallFinite,⟨e⟩⟩ := smallFreeComplex P finite projective
  let U := ModuleCat.uliftFunctor.{1,0} ℤ_[2]
  let liftModel : DerivedCategory.Q.obj (liftC C) ≅ L := DerivedCategory.Q.mapIso e ≪≫ model.symm
  refine ⟨C,free,smallFinite,((Set.finite_Icc a b).subset ?_),fun n ↦ ?_,fun i ↦ ?_⟩
  · intro i hi
    by_contra bad
    apply hi
    have zero : IsZero (P.X i) := by
      by_cases lo : i < a
      · exact P.isZero_of_isStrictlyGE a i lo
      · exact P.isZero_of_isStrictlyLE b i (by simp only [Set.mem_Icc,not_and_or,not_le] at bad; omega)
    rw [IsZero.iff_id_eq_zero]
    apply U.zero_of_map_zero
    rw [U.map_id]
    exact (zero.of_iso (HomologicalComplex.Hom.isoApp e i)).eq_of_src _ _
  · let D := totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := 2) (n+1))
    exact ⟨D.functor.mapIso liftModel ≪≫ (levels n).some⟩
  · let eqv : U.obj (C.homology i) ≅ ModuleCat.of ℤ_[2] (limitCohomology T i) := ((C.sc i).mapHomologyIso U).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} ℤ_[2]) i).app (liftC C)).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso liftModel ≪≫ (cohom i).some
    exact ⟨ ULift.moduleEquiv.symm.trans eqv.toLinearEquiv⟩

private theorem rankAfterScalarExtension (C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ) (i : ℤ)
    (E : Type) [Field E] [Algebra ℚ_[2] E] [Algebra ℤ_[2] E] [IsScalarTower ℤ_[2] ℚ_[2] E] :
    finrank E ((((ModuleCat.extendScalars (algebraMap ℤ_[2] E)).mapHomologicalComplex _).obj C).homology i) =
      finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] (C.homology i)) := by
  let G := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ_[2] E)
  let : Module.Flat ℤ_[2] E := Module.Flat.trans ℤ_[2] ℚ_[2] E
  let : PreservesFiniteLimits G := extendScalars_preservesFiniteLimits_of_flat' _
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : PreservesColimitsOfSize.{0,0} G := (ModuleCat.extendRestrictScalarsAdj _).leftAdjoint_preservesColimits
  let eqv := ((C.sc i).mapHomologyIso G).toLinearEquiv
  exact (eqv.trans (EtaleLinearHom.extendScalarsTensor ℤ_[2] E (C.homology i))).finrank_eq.trans ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[2] ℚ_[2] E E
    (C.homology i)).symm.finrank_eq.trans Module.finrank_baseChange)

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property),
    HasWeakSheafify ((SmallEtale.topology B Y.obj Y.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [IsNoetherian X.obj] [ConnectedSpace X.obj] (x : GeometricPoint X.obj) {r : ℕ}
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
  (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q) (aux : 2 ≠ p)

local notation "F" => representationLAdicSheaf B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ hρ
local notation "K" => AlgebraicClosure k
local notation "level" n => DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{0,0}
  (ZMod (2^((n)+1))) f j K (LAdicSheaf.levelComplex B X 2 (F) n))
local notation "rational" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j K (F) i
include p q card aux in
/-- One small integral complex gives the entire tower of actual compactly supported
finite coefficient complexes, and its rational cohomology in every degree. -/
theorem etaleRepresentation_compactIntegralModel :
    ∃ C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ,
      (∀ i, Module.Free ℤ_[2] (C.X i)) ∧ (∀ i, Module.Finite ℤ_[2] (C.X i)) ∧
      {i | ¬ IsZero (C.X i)}.Finite ∧
      (∀ n, Nonempty ((totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := 2) (n+1))).functor.obj
        (DerivedCategory.Q.obj (liftC C)) ≅ level n)) ∧
      (∀ i, Nonempty ((ℚ_[2] ⊗[ℤ_[2]] (C.homology i)) ≃ₗ[ℚ_[2]] rational i)) ∧
      ∀ (E : Type) [Field E] [Algebra ℚ_[2] E] [Algebra ℤ_[2] E] [IsScalarTower ℤ_[2] ℚ_[2] E] (i : ℤ),
        finrank E ((((ModuleCat.extendScalars (algebraMap ℤ_[2] E)).mapHomologicalComplex _).obj C).homology i) =
          finrank ℚ_[2] (rational i) := by
  let flat (n : ℕ) : PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 (F) n) := powExact_etaleLevel_representationLAdicSheaf B X x ρ hρ n
  let perf (n : ℕ) : IsPerfect (level n) := isPerfect_compactSupportFrobeniusCohomology_levelComplex_representationLAdicSheaf
    B X 2 x ρ hρ f j K p q card aux n
  let T : PerfectTower.{1} 2 := LAdicSheaf.geometricPerfectTower B X 2 f j K p q card (F) flat perf
  obtain ⟨C,free,finite,bounded,levels,cohom⟩ := smallPerfectTowerModel T
  let compare (i : ℤ) : (ℚ_[2] ⊗[ℤ_[2]] (C.homology i)) ≃ₗ[ℚ_[2]] rational i := by
    let rat := Marmon.geometricTowerRationalIso B X f j K p q card (F) flat perf i
    exact ((cohom i).some.baseChange ℤ_[2] ℚ_[2] _ _).trans rat.symm.toLinearEquiv
  refine ⟨C,free,finite,bounded,levels,fun i ↦ ⟨compare i⟩,?_⟩
  intro E _ _ _ _ i
  exact (rankAfterScalarExtension C i E).trans (compare i).finrank_eq

end DimensionGrowth.Fourier
