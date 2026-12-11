/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveContactPolePlaces

/-! The height-one primes of a normalized affine coordinate ring identify
with their ordinary closed centers on the proper curve. The identification
respects every local order, including those of moving numerators. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Polynomial
namespace DimensionGrowth.EtaleCompactSections

variable {k R : Type} [Field k] [CommRing R] [IsDedekindDomain R]
  {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] [Algebra R C.functionField]
  [IsFractionRing R C.functionField]

/-- A height-one prime and a closed point have the same center if their
ordinary local rings agree inside the common function field. -/
def affinePrimeHasCenter (p : HeightOneSpectrum R) (x : closedPoints C) : Prop :=
  ∃ e : Localization.AtPrime p.asIdeal ≃+* C.presheaf.stalk x.val,
    ∀ z, algebraMap (C.presheaf.stalk x.val) C.functionField (e z) =
      algebraMap (Localization.AtPrime p.asIdeal) C.functionField z

variable (f : C ⟶ Spec (.of k)) [IsProper f] [C.IsSeparated] (r : k →+* R)
  (scalars : (algebraMap R C.functionField).comp r = EtaleField.functionFieldConstants f)
  (dim : topologicalKrullDim C = 1) (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

include scalars dim regular in
theorem existsUnique_affinePrimeCenter (p : HeightOneSpectrum R) :
    ∃! x : closedPoints C, affinePrimeHasCenter p x := by
  let L := Localization.AtPrime p.asIdeal
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot L
  let φ := (algebraMap R L).comp r
  have over : (algebraMap L C.functionField).comp φ = (Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ f)).hom := by
    rw [← functionFieldConstants_eq_genericPreimage,← scalars]
    ext a
    exact (IsScalarTower.algebraMap_apply R L C.functionField _).symm
  obtain ⟨x,⟨e,he⟩,unique⟩ := properCurve_uniqueDVRCenter L f (Spec.map (CommRingCat.ofHom φ)) dim
    (fun z hz ↦ by have := regular ⟨z,hz⟩; infer_instance) (curveValuationSquare_of_scalarMap L f φ over)
  refine ⟨x,⟨e.symm,fun z ↦ ?_⟩,?_⟩
  · rw [← he,e.apply_symm_apply]
  · rintro y ⟨v,hv⟩
    exact unique y ⟨v.symm,fun a ↦ by rw [← hv,v.apply_symm_apply]⟩

/-- The actual closed center of an affine prime. -/
def affinePrimeCenter (p : HeightOneSpectrum R) : closedPoints C :=
  (existsUnique_affinePrimeCenter f r scalars dim regular p).exists.choose

theorem affinePrimeCenter_hasCenter (p : HeightOneSpectrum R) :
    affinePrimeHasCenter p (affinePrimeCenter f r scalars dim regular p) :=
  (existsUnique_affinePrimeCenter f r scalars dim regular p).exists.choose_spec

/-- Different height-one primes have different closed centers. -/
theorem affinePrimeCenter_injective : Function.Injective (affinePrimeCenter f r scalars dim regular) := by
  intro p q same
  let x := affinePrimeCenter f r scalars dim regular q
  have hp := affinePrimeCenter_hasCenter f r scalars dim regular p
  rw [same] at hp
  obtain ⟨ep,op⟩ := hp
  obtain ⟨eq,oq⟩ := affinePrimeCenter_hasCenter f r scalars dim regular q
  apply HeightOneSpectrum.ext
  ext a
  have sameMap : ep (algebraMap R (Localization.AtPrime p.asIdeal) a) =
      eq (algebraMap R (Localization.AtPrime q.asIdeal) a) := by
    apply IsFractionRing.injective (C.presheaf.stalk x.val) C.functionField
    rw [op,oq,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p.asIdeal) p.asIdeal,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q.asIdeal) q.asIdeal]
  change ¬ IsUnit _ ↔ ¬ IsUnit _
  rw [← isUnit_map_iff ep,← isUnit_map_iff eq,sameMap]

/-- The center identifies the usual order of every rational unit on
the curve with its normalized order in the local ring of the prime. -/
theorem affinePrimeCenter_order (p : HeightOneSpectrum R) (a : Additive C.functionFieldˣ) :
    let L := Localization.AtPrime p.asIdeal
    haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot L
    C.ord a.toMul.val (affinePrimeCenter f r scalars dim regular p).val = cartierLocalOrder L C.functionField a := by
  let x := affinePrimeCenter f r scalars dim regular p
  let L := Localization.AtPrime p.asIdeal
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot L
  have := regular x
  obtain ⟨e,he⟩ := affinePrimeCenter_hasCenter f r scalars dim regular p
  have hx : Order.coheight x.val = 1 := (curveClosedEquivCodimensionOne dim x).property
  change C.ord a.toMul.val x.val = cartierLocalOrder L C.functionField a
  rw [C.ord_eq_unzero_ordHom hx a.toMul.ne_zero,WithZero.toAdd_unzero_eq_log]
  exact (dvrOrder_eq_of_commonFieldEquiv e he a).symm

/-- An affine model inside a proper-curve stalk contracts its maximal
ideal to a nonzero prime of the model. A uniformizer supplies a nonzero
element of that contraction after clearing one denominator. -/
theorem affineStalkContraction_ne_bot (x : closedPoints C) [IsDiscreteValuationRing (C.presheaf.stalk x.val)]
    (j : R →+* C.presheaf.stalk x.val)
    (over : ∀ a, algebraMap _ C.functionField (j a) = algebraMap R C.functionField a) :
    (IsLocalRing.maximalIdeal (C.presheaf.stalk x.val)).comap j ≠ ⊥ := by
  let T := C.presheaf.stalk x.val
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨a,b,hb,repr⟩ := IsFractionRing.div_surjective (A := R) (algebraMap T C.functionField π)
  have den : algebraMap R C.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R C.functionField)).mpr (nonZeroDivisors.ne_zero hb)
  have eq : j a = π * j b := by
    apply IsFractionRing.injective T C.functionField
    rw [map_mul,over,over]
    exact (div_eq_iff den).mp repr
  have na : a ≠ 0 := by
    intro z
    rw [z,map_zero,zero_div] at repr
    exact hπ.ne_zero ((IsFractionRing.injective T C.functionField) (repr.symm.trans (map_zero _).symm))
  have mem : a ∈ (IsLocalRing.maximalIdeal T).comap j := by
    change j a ∈ IsLocalRing.maximalIdeal T
    rw [eq]
    exact (IsLocalRing.maximalIdeal T).mul_mem_right _ hπ.not_isUnit
  intro bot
  exact na (Ideal.mem_bot.mp (bot ▸ mem))

/-- A closed curve point at which the normalized ring is regular is the
center of a unique height-one prime of that ring. -/
theorem exists_affinePrimeCenter_of_stalkMap (x : closedPoints C) (j : R →+* C.presheaf.stalk x.val)
    (over : ∀ a, algebraMap _ C.functionField (j a) = algebraMap R C.functionField a) :
    ∃ p : HeightOneSpectrum R, affinePrimeCenter f r scalars dim regular p = x := by
  have := regular x
  let q := (IsLocalRing.maximalIdeal (C.presheaf.stalk x.val)).comap j
  have nq : q ≠ ⊥ := affineStalkContraction_ne_bot x j over
  let p : HeightOneSpectrum R := ⟨q,inferInstance,nq⟩
  exact ⟨p,(existsUnique_affinePrimeCenter f r scalars dim regular p).unique
    (affinePrimeCenter_hasCenter f r scalars dim regular p)
    ⟨normalizedPrimeLocalEquiv j over nq,normalizedPrimeLocalEquiv_over j over nq⟩⟩

/-- The ordinary order at a finite center, for any nonzero element of
the original affine ring, is the length in its height-one localization. -/
theorem affinePrimeCenter_regularOrder (p : HeightOneSpectrum R) (a : R) (ha : a ≠ 0) :
    C.ord (algebraMap R C.functionField a) (affinePrimeCenter f r scalars dim regular p).val =
      ((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a)).toNat : ℤ) := by
  let x := affinePrimeCenter f r scalars dim regular p
  let L := Localization.AtPrime p.asIdeal
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot L
  have nz := (map_ne_zero_iff _ (IsFractionRing.injective R C.functionField)).mpr ha
  let u : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 _ nz)
  have ord := affinePrimeCenter_order f r scalars dim regular p u
  have n := cartierLocalOrder_of_regular (R := L) u (algebraMap R L a) (IsScalarTower.algebraMap_apply ..)
  obtain ⟨e,he⟩ := affinePrimeCenter_hasCenter f r scalars dim regular p
  have ev : algebraMap (C.presheaf.stalk x.val) C.functionField (e (algebraMap R L a)) =
      algebraMap R C.functionField a := (he _).trans (IsScalarTower.algebraMap_apply ..).symm
  have nonneg : 0 ≤ C.ord (algebraMap R C.functionField a) x.val :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,ev⟩
  change C.ord (algebraMap R C.functionField a) x.val = _ at ord ⊢
  rw [← ord] at n
  exact (Int.toNat_of_nonneg nonneg).symm.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) n)

include scalars dim regular in
/-- The center map of a finite normalized parameter algebra identifies its
height-one primes with exactly the closed points away from the poles of X. -/
theorem affinePrimeCenter_range_parameter [Algebra k[X] R] [Algebra.IsIntegral k[X] R]
    (t : C.functionField)
    (parameter : algebraMap R C.functionField (algebraMap k[X] R Polynomial.X) = t)
    (coeff : ∀ b : k, algebraMap R C.functionField (algebraMap k[X] R (Polynomial.C b)) =
      EtaleField.functionFieldConstants f b) (x : closedPoints C) :
    x ∈ Set.range (affinePrimeCenter f r scalars dim regular) ↔ 0 ≤ C.ord t x.val := by
  let T := C.presheaf.stalk x.val
  let i := algebraMap T C.functionField
  let Xr := algebraMap k[X] R Polynomial.X
  have := regular x
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨e,over⟩ := hp ▸ affinePrimeCenter_hasCenter f r scalars dim regular p
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
    refine ⟨e (algebraMap R (Localization.AtPrime p.asIdeal) Xr),?_⟩
    rw [over,← IsScalarTower.algebraMap_apply,parameter]
  · intro ht
    obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ht
    let φ := (algebraMap R C.functionField).comp (algebraMap k[X] R)
    let ψ := Polynomial.eval₂RingHom (curveStalkConstants f x.val) u
    have compat : i.comp ψ = φ := by
      apply Polynomial.ringHom_ext
      · intro b
        simpa [ψ,φ,i] using (curveStalkConstants_functionField f x.val b).trans (coeff b).symm
      · simpa [ψ,φ,parameter] using hu
    letI := ψ.toAlgebra
    letI := φ.toAlgebra
    have : IsScalarTower k[X] R C.functionField := .of_algebraMap_eq' rfl
    have : IsScalarTower k[X] T C.functionField := .of_algebraMap_eq' compat.symm
    obtain ⟨j,hj,_⟩ := integralCoordinate_existsUnique_map (B := k[X]) (A := R) (T := T) (F := C.functionField)
    exact exists_affinePrimeCenter_of_stalkMap f r scalars dim regular x j hj

end DimensionGrowth.EtaleCompactSections
