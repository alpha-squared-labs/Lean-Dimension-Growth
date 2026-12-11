/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniAffineMember
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyNormalization
import all DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniArithmeticDivisor

/-! The reduced member of a marked system and its actual restricted cover.
A closed immersion with the same support can be used throughout, so nilpotents
in the specialized divisor do not affect either irreducibility test. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Irreducibility of the inverse image of the support of a closed immersion
is exactly irreducibility of its scheme-theoretic pullback. -/
theorem irreducibleSpace_pullback_closed {Z X Y : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (g : Y ⟶ X)
    (h : IsIrreducible (g ⁻¹' Set.range i)) : IrreducibleSpace (pullback i g : Scheme.{0}) := by
  rw [←Scheme.Pullback.range_snd] at h
  exact (pullback.snd i g).isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr (Subtype.irreducibleSpace h)

variable (D : FamilyDivisors.{0,0}) {K Ω : Type} [Field K] [Field Ω] [Algebra D.k K] [Algebra D.k Ω]
    [Algebra K Ω] [IsScalarTower D.k K Ω] [IsSepClosure K Ω]
    (a : Fin (Module.finrank D.k D.V) → K)
    {Z : Scheme.{0}} (i : Z ⟶ D.baseChange K) [IsClosedImmersion i]
    (support : Set.range i = (D.specializedDivisor K a).supportSet)

include support in
/-- The actual reduced affine model of the chosen arithmetic divisor is
geometrically irreducible whenever its geometric section has irreducible support. -/
theorem geometricallyIrreducible_bertiniClosedModel
    (geom : let A := D.baseChangeFamily Ω
      IsIrreducible (A.divisorSet (∑ j, (show A.k from algebraMap K Ω (a (finCongr (D.finrank_baseChangeFamily Ω) j))) • A.basis j))) :
    GeometricallyIrreducible (i ≫ D.baseChangeToSpec K) := by
  let A := D.baseChangeFamily Ω
  let B := D.baseChangeComparison Ω K Ω
  let q := A.baseChangeToX A.k
  have : IsIso q := A.isIso_baseChangeToX A.k Function.bijective_id
  let e := asIso q
  have eq : e.inv ≫ B = bertiniFieldProjection D K Ω := rfl
  have rangeIrr : IsIrreducible ((bertiniFieldProjection D K Ω) ⁻¹' Set.range i) := by
    rw [support,←bertiniFieldProjection_divisorSet D K Ω a]
    exact geom
  have image := rangeIrr.image e.inv e.inv.continuous.continuousOn
  have back : e.inv ⁻¹' (B ⁻¹' Set.range i) = (bertiniFieldProjection D K Ω) ⁻¹' Set.range i := by
    ext x
    change (e.inv ≫ B) x ∈ Set.range i ↔ (bertiniFieldProjection D K Ω) x ∈ Set.range i
    exact iff_of_eq (congrArg (fun f : A.X ⟶ D.baseChange K ↦ f x ∈ Set.range i) eq)
  have sur : Function.Surjective e.inv := (Scheme.homeoOfIso e.symm).surjective
  rw [←back,Set.image_preimage_eq _ sur] at image
  have : IrreducibleSpace (pullback i B : Scheme.{0}) := irreducibleSpace_pullback_closed i B image
  let cart := (IsPullback.of_hasPullback i B).flip.paste_horiz (D.isPullback_baseChangeComparison Ω K Ω).flip
  have witness : IrreducibleSpace (pullback (i ≫ D.baseChangeToSpec K) (Spec.algebraMap K Ω) : Scheme.{0}) :=
    (Scheme.homeoOfIso cart.flip.isoPullback).irreducibleSpace_iff.mp inferInstance
  exact ((geometricallyIrreducible_tfae_of_isSepClosure K Z (i ≫ D.baseChangeToSpec K) Ω).out 3 1).mp witness

end DimensionGrowth
