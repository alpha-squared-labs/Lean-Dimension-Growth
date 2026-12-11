/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCyclicCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.FiniteFieldCohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSmallEtaleSiteComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.EtaleSiteStalkFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ConstructibleCurveCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness
import TauCeti.FieldTheory.Finite.GaloisZHat

/-! Cohomology of a finite constructible coefficient sheaf on the spectrum
of a finite field. Degree one is computed on the original continuous action
of its arithmetic Frobenius. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard GeometricPoint.residueFieldAlgebra
  Stacks.DiscreteModuleTopology.hasForget₂ModuleCatTopCat Stacks.DiscreteModuleTopology.actionDiscreteTopology
  hasExt_smallEtaleSheaf_objectUniverse
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k : Type) [Field k] [Fintype k]
local notation "X" => Spec (.of k)
local notation "pt" => GeometricPoint.ofAlgebraicClosure k

/-- At a geometric point of a finite field, arithmetic Frobenius is a
topological generator of the absolute Galois group of its residue field. -/
theorem finiteFieldPoint_denseGenerator (s : GeometricPoint (X)) :
    ∃ σ : GeometricPoint.absoluteGaloisGroup s, (Subgroup.zpowers σ).topologicalClosure = ⊤ := by
  let K := (X).residueField (s.hom default)
  let L := GeometricPoint.separableClosure s
  let e := Scheme.Spec.residueFieldIsoOfField (s.hom default)
  have : Finite K := Finite.of_injective _ e.commRingCatIsoToRingEquiv.injective
  let : Fintype K := Fintype.ofFinite K
  exact ⟨FiniteField.frobeniusAlgEquivOfAlgebraic K L,
    TauCeti.FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic K L⟩

/-- A torsion abelian sheaf with finite geometric stalk has finite étale
cohomology in every degree over the original finite field. -/
theorem finiteField_finiteSheafCohomology (F : Sheaf (X).smallEtaleTopology AddCommGrpCat.{1})
    (tors : Stacks.Torsion.torsionSheafProperty (X).smallEtaleTopology F)
    (fin : Finite ↑(((Scheme.pointSmallEtale (pt).hom).sheafFiber (A := AddCommGrpCat.{1})).obj F)) (n : ℕ) :
    Finite (Sheaf.H.{1,1} F n) := by
  let B := BigEtaleSite.containing (X)
  let h := BigEtaleSite.contains_containing (X)
  let Γ := GeometricPoint.absoluteGaloisGroup (pt)
  let G := (smallEtaleSheafRestriction B k h).obj F
  let A := (abelianEtaleStalkEquivalence.{0,1} B k h (pt)).functor.obj G
  let M := (etaleContinuousGModuleEquivalence.{0,1} B k h (pt)).functor.obj G
  let e := continuousGModuleEquivContinuousGAddCommGrp.{0,1} Γ
  let φ : (ContinuousGAddCommGrp.forget Γ).obj (e.functor.obj M) ≅
      etaleStalk B (X) h (pt) G.obj := (ContinuousGAddCommGrp.forget Γ).mapIso (e.counitIso.app A) ≪≫
      (abelianEtaleStalkEquivalenceIso.{0,1} B k h (pt)).app G
  let fibre := SmallEtale.etaleStalkSheafEquivInverseIso B (X) h AddCommGrpCat.{1} (pt) F
  have fm : Finite M.obj.obj.V := Finite.of_equiv _ (φ ≪≫ fibre).addCommGroupIsoToAddEquiv.toEquiv.symm
  let c (i : ℕ) := smallEtaleSheafCohomologyAddEquivContinuousGroupCohomology B k h (pt) F i
  match n with
  | 0 =>
    let I := continuousGModuleInvariants.{0,1} Γ
    have : PreservesFiniteLimits I := preservesFiniteLimits_invariants Γ
    have : Finite (I.obj M) := @Finite.of_injective _ M.obj.obj.V fm (fun v : I.obj M ↦ v.val) (fun _ _ eq ↦ Subtype.ext eq)
    let z := (rightDerivedPlusZeroIso I).app M
    exact Finite.of_equiv _ (z.addCommGroupIsoToAddEquiv.trans (c 0).symm).toEquiv
  | 1 =>
    obtain ⟨σ,dense⟩ := finiteFieldPoint_denseGenerator k (pt)
    have := finite_firstCohomology_of_denseGenerator σ dense M
    exact Finite.of_equiv _ (c 1).toEquiv.symm
  | n+2 =>
    have := subsingleton_sheafH_spec_of_forall_brauer k (fun K' _ _ _ y ↦ by
      have : Finite K' := Module.finite_of_finite k
      exact brauerGroup_eq_one_of_isCField K' (IsCField.of_finite K') y) F tors (n+2) (by omega)
    exact Finite.of_subsingleton

/-- All ordinary derived global sections of a constructible sheaf of
modules over a finite coefficient ring on Spec k are finite. -/
theorem finiteField_finiteModuleCohomology (Λ : Type) [CommRing Λ] [Finite Λ]
    (F : EtaleModules.{0,0} Λ (X)) (cons : IsConstructibleEtaleModule Λ F) (n : ℕ) :
    Finite (((etaleModuleGlobalSections.{0,0} Λ (X)).rightDerived n).obj F) := by
  let B := BigEtaleSite.containing (X)
  let h := BigEtaleSite.contains_containing (X)
  let s := Scheme.pointSmallEtale (pt).hom
  have : Module.Finite Λ ↑((s.sheafFiber (A := ModuleCat.{1} Λ)).obj F) := finite_sheafFiber_of_isConstructibleEtaleSiteModuleSheaf B
    (B.obj (X) h) Λ F ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B h F).mp cons) (pt)
  have : Finite ↑((s.sheafFiber (A := ModuleCat.{1} Λ)).obj F) := Module.finite_of_finite Λ
  let R := (etaleModuleForgetAb.{0,0} Λ (X)).obj F
  let z := (s.sheafFiberCompIso (forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1})).app F
  have fin : Finite ↑((s.sheafFiber (A := AddCommGrpCat.{1})).obj R) := Finite.of_equiv ↑((s.sheafFiber (A := ModuleCat.{1} Λ)).obj F) z.addCommGroupIsoToAddEquiv.toEquiv.symm
  have tors := torsionSheafProperty_etaleModuleForget_obj_of_nsmul_eq_zero Λ (Nat.card Λ) Nat.card_pos
    (by rw [← nsmul_one]; exact card_nsmul_eq_zero') F
  have finiteH := finiteField_finiteSheafCohomology k R tors fin n
  let a := (etaleModuleCohomologyForgetIso.{0,0} Λ (X) n).app F
  let b := (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0,0,1} (X).smallEtaleTopology n).app R
  exact Finite.of_equiv (Sheaf.H.{1,1} R n) (a ≪≫ b).addCommGroupIsoToAddEquiv.toEquiv.symm

end DimensionGrowth.Fourier
