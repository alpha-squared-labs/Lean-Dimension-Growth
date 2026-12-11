/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeRealizableRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedOrderPullback
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! Independently chosen companion loci for finitely many source pieces
admit one affine parameter open with all the original tower comparisons. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" u:arg => etaleModuleInverseImage.{0,0} (O) (u)
local notation "Tower" => ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) Y

/-- Both conditions on the original integral diagram, at a specified mark
on its parameter open. -/
@[expose] def finiteRealizableOnOpen (D : Tower) (U : Y.Opens) [IrreducibleSpace U.toScheme] (u : GeometricPoint U.toScheme) : Prop :=
  FiniteLissePrecisionAt ι ψ u (D ⋙ pull U.ι) ∧ isRealizableCharacterTower ι ψ u (U.ι ≫ f) (D ⋙ pull U.ι)

private def restrictTowerLEIso {R : Type} [CommRing R] {Y : Scheme.{0}} (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R Y)
    {U V : Y.Opens} (h : U ≤ V) : (D ⋙ etaleModuleInverseImage R V.ι) ⋙ etaleModuleInverseImage R (Y.homOfLE h) ≅ D ⋙ etaleModuleInverseImage R U.ι := by
  let j := Y.homOfLE h
  let c : etaleModuleInverseImage R U.ι ≅ etaleModuleInverseImage R V.ι ⋙ etaleModuleInverseImage R j :=
    eqToIso (congrArg (etaleModuleInverseImage.{0,0} R) (Y.homOfLE_ι h).symm) ≪≫ etaleModuleInverseImageCompIso R j V.ι
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D c.symm

/-- A common smaller open inherits all finite lisse levels, including for
rows for which a companion has yet to be constructed. -/
theorem finiteLissePrecisionOnOpen_of_le (D : Tower) (U V : Y.Opens) [IsNormal V.toScheme] [IrreducibleSpace V.toScheme]
    (h : U ≤ V) (u : GeometricPoint U.toScheme) (v : GeometricPoint V.toScheme) (l : FiniteLissePrecisionAt ι ψ v (D ⋙ pull V.ι)) :
    FiniteLissePrecisionAt ι ψ u (D ⋙ pull U.ι) :=
  FiniteLissePrecisionAt.of_iso ι ψ u (finiteLissePrecision_pullback ι ψ isGeometricallyUnibranch_of_isNormal v (Y.homOfLE h) u (D ⋙ pull V.ι) l) (restrictTowerLEIso D h)

/-- Shrink an open and change its mark while preserving both assertions. -/
theorem finiteRealizableOnOpen_of_le (D : Tower) (U V : Y.Opens) [IsNormal V.toScheme] [IrreducibleSpace U.toScheme]
    [IrreducibleSpace V.toScheme] (h : U ≤ V) (u : GeometricPoint U.toScheme) (v : GeometricPoint V.toScheme)
    (good : finiteRealizableOnOpen ι ψ f D V v) : finiteRealizableOnOpen ι ψ f D U u := by
  let j := Y.homOfLE h
  have : IsNormal U.toScheme := isNormal_of_isOpenImmersion j
  have ub : IsGeometricallyUnibranch U.toScheme := isGeometricallyUnibranch_of_isNormal
  have vb : IsGeometricallyUnibranch V.toScheme := isGeometricallyUnibranch_of_isNormal
  have deg (w : closedPoints U.toScheme) : residueFieldMapDegree j w = 1 := by
    let := (j.residueFieldMap w.val).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (j.residueFieldMap w.val))
  obtain ⟨l,r⟩ := finiteRealizable_pullback_degree_one ι ψ vb ub v j u (D ⋙ pull V.ι) good.1 (V.ι ≫ f) deg good.2
  have base : j ≫ (V.ι ≫ f) = U.ι ≫ f := by rw [←Category.assoc,Scheme.homOfLE_ι]
  simp only [base] at r
  exact finiteRealizable_of_iso ι ψ ub u (U.ι ≫ f) (restrictTowerLEIso D h) l r

/-- Each finite piece may start with its own open and its own mark. The common
open is affine and works at every mark and for every row in the given family. -/
theorem exists_common_finiteRealizableOpen [IsIntegral Y] [IsNormal Y] {A Q : Type} [Fintype A]
    (D : A → Q → Tower) (good : ∀ a, ∃ (V : Y.Opens) (ir : IrreducibleSpace V.toScheme), letI := ir
      ∃ v : GeometricPoint V.toScheme, ∀ q, finiteRealizableOnOpen ι ψ f (D a q) V v) :
    ∃ W : Y.Opens, IsAffineOpen W ∧ (W : Set Y).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (u : GeometricPoint W.toScheme) (a q),
      finiteRealizableOnOpen ι ψ f (D a q) W u := by
  classical
  choose V ir v row using good
  have ne (a : A) : (V a : Set Y).Nonempty := by
    obtain ⟨x⟩ := (ir a).toNonempty
    exact ⟨x.val,x.property⟩
  have meet (s : Finset A) : ((s.inf V : Y.Opens) : Set Y).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.inf_insert]
      exact nonempty_preirreducible_inter (V a).isOpen (s.inf V).isOpen (ne a) ih
  obtain ⟨x,hx⟩ := meet Finset.univ
  obtain ⟨_,⟨W,aff,rfl⟩,hW,sub⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx (Finset.univ.inf V).isOpen
  refine ⟨W,aff,⟨x,hW⟩,?_⟩
  intro irW u a q
  have inside : W ≤ V a := le_trans sub (Finset.inf_le (f:=V) (Finset.mem_univ a))
  exact finiteRealizableOnOpen_of_le ι ψ f (D a q) W (V a) inside u (v a) (row a q)

end DimensionGrowth.Deligne
