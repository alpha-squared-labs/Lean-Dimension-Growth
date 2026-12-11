/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleNormalCurveDivisors
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Jacobson.Ring

/-! A local parameter of an affine normal curve over an algebraically closed
field gives an étale chart around the specified closed point. -/

@[expose] public noncomputable section
open AlgebraicGeometry Polynomial IsLocalRing
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] (q : Ideal B) [q.IsMaximal]
local notation "S" => Localization.AtPrime q

omit [Algebra.FiniteType k B] in
/-- A nonzero element of a proper prime ideal cannot be algebraic over
an algebraically closed ground field. -/
theorem affineCoordinate_transcendental {a : B} (ha : a ∈ q) (nz : a ≠ 0) : Transcendental k a := by
  intro alg
  let u : integralClosure k B := ⟨a,alg.isIntegral⟩
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).surjective u
  have eq : algebraMap k B c = a := congrArg Subtype.val hc
  have hc0 : c ≠ 0 := fun h ↦ nz (eq.symm.trans (h ▸ map_zero _))
  exact (inferInstance : q.IsPrime).ne_top (q.eq_top_of_isUnit_mem ha (eq ▸ (isUnit_iff_ne_zero.mpr hc0).map _))

/-- Choose a numerator of a local uniformizer. Its image still generates
the maximal ideal, because the denominator is a local unit. -/
theorem exists_affineUniformizer [IsDiscreteValuationRing S] :
    ∃ a ∈ q, a ≠ 0 ∧ maximalIdeal S = Ideal.span {algebraMap B S a} := by
  obtain ⟨π,irr⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨⟨a,s⟩,eq⟩ := IsLocalization.surj q.primeCompl π
  have hu := IsLocalization.map_units S s
  have ass : Associated π (algebraMap B S a) := ⟨hu.unit,by simpa only [IsUnit.unit_spec] using eq⟩
  have gen := irr.maximalIdeal_eq.trans (Ideal.span_singleton_eq_span_singleton.mpr ass)
  have mem : algebraMap B S a ∈ maximalIdeal S := gen ▸ Ideal.subset_span (Set.mem_singleton _)
  refine ⟨a,(IsLocalization.AtPrime.to_map_mem_maximal_iff S q a).mp mem,?_,gen⟩
  intro zero
  exact irr.ne_zero ((ass.eq_zero_iff).mpr (zero ▸ map_zero _))

/-- For this choice of affine coordinate the algebra is étale in a
principal neighbourhood of the given maximal ideal. -/
theorem affineUniformizer_etaleAt {a : B} (ha : a ∈ q) (nz : a ≠ 0)
    (gen : maximalIdeal S = Ideal.span {algebraMap B S a}) :
    letI := (aeval (R := k) a).toRingHom.toAlgebra
    Algebra.IsEtaleAt (Polynomial k) q := by
  let A := Polynomial k
  let : Algebra A B := (aeval (R := k) a).toRingHom.toAlgebra
  have tower : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c ↦ (aeval_C a c).symm
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((RingHom.injective_iff_ker_eq_bot _).mpr ((RingHom.ker_eq_bot_iff_eq_zero _).mpr
      (fun p hp ↦ by by_contra ne; exact affineCoordinate_transcendental (k := k) q ha nz ⟨p,ne,hp⟩)))
  let Q := q.under A
  let := Localization.AtPrime.algebraOfLiesOver Q q
  have towerResidue : IsScalarTower k Q.ResidueField q.ResidueField := IsScalarTower.of_algebraMap_eq
    fun c ↦ ((Ideal.ResidueField.mapₐ Q q (aeval (R := k) a) rfl).commutes c).symm
  have : Algebra.FiniteType k q.ResidueField := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k B) (inferInstance : Algebra.FiniteType B q.ResidueField)
  have : Module.Finite k q.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  have sep : Algebra.IsSeparable Q.ResidueField q.ResidueField :=
    Algebra.isSeparable_tower_top_of_isSeparable k _ _
  have un : Algebra.IsUnramifiedAt A q := by
    apply (Algebra.isUnramifiedAt_iff_map_eq A Q q).mpr
    refine ⟨sep, le_antisymm ?_ ?_⟩
    · apply Ideal.map_le_iff_le_comap.mpr
      intro v hv
      change algebraMap A S v ∈ maximalIdeal S
      rw [IsScalarTower.algebraMap_apply A B S]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q _).mpr hv
    · rw [gen,Ideal.span_singleton_le_iff_mem]
      have evX : algebraMap A B (X : Polynomial k) = a := aeval_X a
      have hX : (X : Polynomial k) ∈ Q := by
        change algebraMap A B X ∈ q
        rwa [evX]
      have hm := Ideal.mem_map_of_mem (algebraMap A S) hX
      simpa only [IsScalarTower.algebraMap_apply A B S,evX] using hm
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q

end DimensionGrowth.EtaleCompactSections
