/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactDirectImageWeights
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveModel
public import Mathlib.FieldTheory.LinearDisjoint

/-! A connected arithmetic cover stays connected over an extension
of degree coprime to the residue degree of one of its closed points. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem connected_of_clopenMap_singleFibre {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ConnectedSpace V] (g : U → V) (ho : IsOpenMap g) (hc : IsClosedMap g) (v : V)
    [Nonempty (g ⁻¹' {v})] [Subsingleton (g ⁻¹' {v})] : ConnectedSpace U := by
  classical
  obtain ⟨p⟩ := ‹Nonempty (g ⁻¹' {v})›
  refine connectedSpace_iff_clopen.mpr ⟨⟨p.val⟩,fun S hS ↦ ?_⟩
  by_contra! h
  have large (T : Set U) (openClosed : IsClopen T) (nonempty : T.Nonempty) : g '' T = Set.univ :=
    (show IsClopen (g '' T) from ⟨hc T openClosed.isClosed, ho T openClosed.isOpen⟩).eq_univ (nonempty.image g)
  obtain ⟨a,ha,ea⟩ : v ∈ g '' S := large S hS h.1 ▸ Set.mem_univ v
  obtain ⟨b,hb,eb⟩ : v ∈ g '' Sᶜ := large Sᶜ hS.compl (Set.nonempty_compl.mpr h.2) ▸ Set.mem_univ v
  have eq : a = b := congrArg Subtype.val (Subsingleton.elim (⟨a,ea⟩ : g ⁻¹' {v}) ⟨b,eb⟩)
  exact hb (eq ▸ ha)

theorem finiteFieldTensor_isField_of_coprime (k L E : Type) [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra k E] [FiniteDimensional k L] [FiniteDimensional k E]
    (cop : (Module.finrank k L).Coprime (Module.finrank k E)) : IsField (L ⊗[k] E) := by
  let a := (IsAlgClosed.lift : L →ₐ[k] AlgebraicClosure k)
  let b := (IsAlgClosed.lift : E →ₐ[k] AlgebraicClosure k)
  have d : a.fieldRange.LinearDisjoint b.fieldRange := IntermediateField.LinearDisjoint.of_finrank_coprime (by
    rw [←a.equivFieldRange.toLinearEquiv.finrank_eq,←b.equivFieldRange.toLinearEquiv.finrank_eq]
    exact cop)
  exact d.isField_of_isAlgebraic' (Or.inl inferInstance)

/-- The original scheme can be arithmetically connected and geometrically
disconnected. One closed point gives an explicit family of extension degrees
over which its base change remains connected. -/
theorem connected_baseChange_of_coprime_closedDegree {k : Type} [Field k] [Finite k]
    {Y : Scheme.{0}} [ConnectedSpace Y] (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (y : closedPoints Y) (K : Type) [Field K] [Finite K] [Algebra k K]
    (cop : (Module.finrank k K).Coprime (residueDegree f y.val)) :
    ConnectedSpace (pullback f (Spec.algebraMap k K) : Scheme.{0}) := by
  let b := Spec.algebraMap k K
  let π := pullback.fst f b
  have : Module.Finite k K := Module.Finite.of_finite
  have : IsFinite b := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale b := (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr
    ⟨Algebra.FormallyEtale.of_isSeparable k K,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩)
  have : IsFinite π := MorphismProperty.pullback_fst f b ‹IsFinite b›
  have : Etale π := MorphismProperty.pullback_fst f b ‹Etale b›
  let E := Y.residueField y.val
  let : Algebra k E := (fieldToResidue f y.val).hom.toAlgebra
  have : Finite E := finite_residueField f y.val y.property
  have : Module.Finite k E := Module.Finite.of_finite
  let : Field (K ⊗[k] E) := (finiteFieldTensor_isField_of_coprime k K E cop).toField
  have small := (IsPullback.of_hasPullback π (Y.fromSpecResidueField y.val)).paste_horiz
    (IsPullback.of_hasPullback f b).flip
  let i := small.isoPullback ≪≫ pullback.congrHom rfl (fromSpecResidueField_comp_eq_specMap_algebraMap f y.val) ≪≫
    pullbackSpecIso k K E
  let e := (π.fiberHomeo y.val).symm.trans (Scheme.homeoOfIso i)
  have : Subsingleton (π ⁻¹' {y.val}) := e.injective.subsingleton
  have : Nonempty (π ⁻¹' {y.val}) := ⟨e.symm (IsLocalRing.closedPoint (K ⊗[k] E))⟩
  exact connected_of_clopenMap_singleFibre π π.isOpenMap π.isClosedMap y.val

end DimensionGrowth
