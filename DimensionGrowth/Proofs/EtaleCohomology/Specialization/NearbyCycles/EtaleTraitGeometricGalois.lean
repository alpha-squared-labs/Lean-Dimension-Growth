/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitConstantRadicals
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.PGroup

/-! The pro-p Galois assertion of SGA 7 I, Exp. I, 4.2(ii)(a) for a
field algebraic over the generic field of a strict trait and containing
algebraically closed constants. -/

@[expose] public noncomputable section
open IsLocalRing IntermediateField
namespace DimensionGrowth.EtaleNearbyCycles

private theorem no_prime_cyclic_extension {C T V : Type} [Field C] [IsAlgClosed C]
    [Field T] [Field V] [Algebra C T] [Algebra T V] [FiniteDimensional T V] [IsGalois T V]
    {q : ℕ} (prime : q.Prime) (nz : (q : T) ≠ 0) (roots : ∀ a : T, ∃ y : T, y^q = a) :
    Module.finrank T V ≠ q := by
  intro degree
  have : Fact q.Prime := ⟨prime⟩
  have : NeZero (q : C) := ⟨fun h ↦ nz (by simpa only [map_natCast,map_zero] using congrArg (algebraMap C T) h)⟩
  have : IsCyclic Gal(V/T) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank T V).trans degree)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C q
  have prim := hζ.map_of_injective (algebraMap C T).injective
  have primitive : (primitiveRoots (Module.finrank T V) T).Nonempty := by
    rw [degree]
    exact ⟨_,(mem_primitiveRoots prime.pos).mpr prim⟩
  obtain ⟨α,⟨a,ha⟩,gen⟩ := exists_root_adjoin_eq_top_of_isCyclic T V primitive
  rw [degree] at ha
  obtain ⟨b,rfl⟩ := roots a
  have root : (Polynomial.X^q - Polynomial.C (b^q) : Polynomial T).eval₂ (algebraMap T V) α = 0 := by
    simpa [Polynomial.eval₂_sub,Polynomial.eval₂_pow,sub_eq_zero] using ha.symm
  have split := X_pow_sub_C_splits_of_isPrimitiveRoot prim (rfl : b^q = b^q)
  obtain ⟨t,ht⟩ := split.mem_range_of_isRoot (Polynomial.monic_X_pow_sub_C _ prime.ne_zero).ne_zero
    (by rwa [Polynomial.IsRoot.def,Polynomial.eval_map] : ((Polynomial.X^q - Polynomial.C (b^q)).map (algebraMap T V)).IsRoot α)
  have eq : (⊥ : IntermediateField T V) = ⊤ :=
    (adjoin_simple_eq_bot_iff.mpr (show α ∈ (⊥ : IntermediateField T V) from ⟨t, ht⟩)).symm.trans gen
  exact prime.ne_one (degree.symm.trans (bot_eq_top_iff_finrank_eq_one.mp eq))

variable {A E C W : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [Field E] [Algebra A E] [IsFractionRing A E] [Field C] [IsAlgClosed C] [Field W]
  [Algebra C W] [Algebra E W] [Algebra.IsAlgebraic E W]
  {b : A} (hb : b ≠ 0) (nonunit : ¬IsUnit b)
  (constant : algebraMap E W (algebraMap A E b) ∈ Set.range (algebraMap C W))
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p]

include hb nonunit constant in
/-- All finite Galois extensions of such a field have p-power degree. -/
theorem strictTrait_geometricFiniteGalois (V : Type) [Field V] [Algebra W V]
    [FiniteDimensional W V] [IsGalois W V] : IsPGroup p (Gal(V/W)) := by
  classical
  apply (isPGroup_iff_primeFactors_card_subset (Fact.out : p.Prime).ne_zero).mpr
  intro q hq
  have prime := Nat.prime_of_mem_primeFactors hq
  suffices q = p by simp only [this,(Fact.out : p.Prime).primeFactors,Finset.mem_singleton]
  by_contra diff
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨σ,ord⟩ := exists_prime_orderOf_dvd_card' q (Nat.dvd_of_mem_primeFactors hq)
  let H := Subgroup.zpowers σ
  let T := fixedField H
  have degree : Module.finrank T V = q := (finrank_fixedField_eq_card H).trans ((Nat.card_zpowers σ).trans ord)
  have unit : IsUnit (q : A) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    exact CharP.cast_ne_zero_of_ne_of_prime (ResidueField A) (p := p) prime (Ne.symm diff)
  let : Algebra E T := ((algebraMap W T).comp (algebraMap E W)).toAlgebra
  let : Algebra C T := ((algebraMap W T).comp (algebraMap C W)).toAlgebra
  have : IsScalarTower E W T := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic E T := Algebra.IsAlgebraic.trans E W T
  let f := (algebraMap E T).comp (algebraMap A E)
  have nz : (q : T) ≠ 0 := by simpa only [map_natCast] using (unit.map f).ne_zero
  obtain ⟨c,hc⟩ := constant
  have hc' : algebraMap E T (algebraMap A E b) ∈ Set.range (algebraMap C T) :=
    ⟨c,congrArg (algebraMap W T) hc⟩
  exact no_prime_cyclic_extension (C := C) prime nz
    (strictTrait_algebraicExtension_root hb nonunit hc' prime unit) degree

include hb nonunit constant in
/-- Every open normal quotient of the absolute Galois group is a p-group. -/
theorem strictTrait_geometricAbsoluteGalois (U : OpenNormalSubgroup (Gal(SeparableClosure W/W))) :
    IsPGroup p (Gal(SeparableClosure W/W) ⧸ U.toSubgroup) := by
  obtain ⟨L,inside⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
    (U : Set (Gal(SeparableClosure W/W)))).mp (U.isOpen.mem_nhds U.one_mem)
  have finite := strictTrait_geometricFiniteGalois hb nonunit constant p L
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
  let res := AlgEquiv.restrictNormalHom (F := W) (K₁ := SeparableClosure W) L
  obtain ⟨n,hn⟩ := finite (res g)
  refine ⟨n,?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply inside
  rw [← L.toIntermediateField.restrictNormalHom_ker]
  exact (map_pow res g _).trans hn

end DimensionGrowth.EtaleNearbyCycles
