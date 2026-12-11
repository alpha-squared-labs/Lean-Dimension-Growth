/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniSectionDimension

/-! A single arithmetic Bertini cut with all the data needed for iteration. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini Stacks.Bertini.AffineFamily
open scoped TensorProduct
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Over a finite extension, take a geometrically irreducible affine
section of dimension exactly one less. It passes through both original
closed points, and its restriction of the original finite étale cover
is arithmetically irreducible. -/
theorem exists_markedMonodromySection (k R : Type) [Field k] [Finite k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (geom : GeometricallyIrreducible (structureMap k R))
    (dim : 2 ≤ ringKrullDim R) (x v : closedPoints (Spec (.of R)))
    {Y : Scheme.{0}} [IsNormal Y] [ConnectedSpace Y] (g : Y ⟶ Spec (.of R)) [IsFinite g] [Etale g] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra k K)
      (Z : Scheme.{0}) (c : Z ⟶ Spec (.of K)) (p : Z ⟶ Spec (.of R)),
      IsAffine Z ∧ IsVariety K c ∧ GeometricallyIrreducible c ∧ IsFinite p ∧
      p ≫ structureMap k R = c ≫ Spec.algebraMap k K ∧
      topologicalKrullDim Z + 1 = ringKrullDim R ∧ IrreducibleSpace (pullback p g : Scheme.{0}) ∧
      ∃ z t : closedPoints Z, p z.val = x.val ∧ p t.val = v.val := by
  classical
  let M : Finset (Ideal R) := {x.val.asIdeal,v.val.asIdeal}
  have maxs (m : Ideal R) (hm : m ∈ M) : m.IsMaximal := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp x.property
    · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp v.property
  obtain ⟨V,_,⟨h⟩,van⟩ := exists_markedAffineBertiniSystem k R geom dim M maxs
  let D := family V
  have : LocallyOfFiniteType D.toBase := h.locallyOfFiniteType
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (g ≫ D.toBase)
  have : Nonempty Y := (inferInstance : ConnectedSpace Y).toNonempty
  obtain ⟨y,-,hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set Y).Nonempty) isOpen_univ.isLocallyClosed
  obtain ⟨K,_,_,fin,-,-,j,a,units,arith,geo⟩ := exists_arithmeticBertiniCoverDivisor D h g ⟨y,hy⟩ 0
  let Ω := AlgebraicClosure k
  let : Algebra K Ω := j.toRingHom.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun t ↦ (j.commutes t).symm
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K:=k) K
  have : IsAlgClosure K Ω := ⟨inferInstance,inferInstance⟩
  let P := reducedBertiniIdeal V K a
  let Q := (R ⊗[k] K) ⧸ P
  let i := reducedBertiniInclusion V K a
  let c := i ≫ D.baseChangeToSpec K
  let p := i ≫ D.baseChangeToX K
  obtain ⟨geomQ,prime⟩ := reducedBertiniMember_geometricallyIrreducible V K a Ω geo
  have : IsDomain Q := (Ideal.Quotient.isDomain_iff_prime _).mpr prime
  have : LocallyOfFiniteType (D.baseChangeToSpec K) := MorphismProperty.pullback_snd _ _ h.locallyOfFiniteType
  have : LocallyOfFiniteType c := locallyOfFiniteType_comp i _
  have : JacobsonSpace (Spec (.of Q)) := LocallyOfFiniteType.jacobsonSpace c
  have : FiniteDimensional k K := Module.Finite.of_finite
  have : IsFinite (Spec.algebraMap k K) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsFinite (D.baseChangeToX K) := MorphismProperty.pullback_fst _ _ ‹IsFinite (Spec.algebraMap k K)›
  have positive := markedBertini_finrank_pos V h
  have nz : a ≠ 0 := fun eq ↦ units ⟨0,positive⟩ (congrFun eq _)
  obtain ⟨z,hz⟩ := reducedBertiniMember_lift_mark V K a x (fun w ↦ van w _ (by simp [M]))
  obtain ⟨t,ht⟩ := reducedBertiniMember_lift_mark V K a v (fun w ↦ van w _ (by simp [M]))
  refine ⟨K,inferInstance,fin,inferInstance,Spec (.of Q),c,p,inferInstance,{},geomQ,inferInstance,?_,?_,
    reducedBertiniMember_irreducibleCover V K a g arith,z,t,hz,ht⟩
  · exact (Category.assoc _ _ _).trans ((i ≫= (D.isPullback_baseChange K).w).trans (Category.assoc _ _ _).symm)
  · rw [show topologicalKrullDim (Spec (.of Q)) = ringKrullDim Q from PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Q]
    exact reducedBertiniMember_dimension V K a geom nz prime

end DimensionGrowth
