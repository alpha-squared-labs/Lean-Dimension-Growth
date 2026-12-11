/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitIntegralExtension
import Mathlib.RingTheory.Nakayama

/-! Separable constants in an extension of strictly local traits with
ramification index one and no new algebraic residue constants. -/

@[expose] public noncomputable section
open IsLocalRing IntermediateField
namespace DimensionGrowth.EtaleNearbyCycles

private theorem finite_local_surjective {R B : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B] [IsLocalHom (algebraMap R B)]
    (res : Function.Surjective (algebraMap (ResidueField R) (ResidueField B)))
    (ideal : (maximalIdeal R).map (algebraMap R B) = maximalIdeal B) :
    Function.Surjective (algebraMap R B) := by
  change Function.Surjective (Algebra.linearMap R B)
  rw [← LinearMap.range_eq_top,← top_le_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top (ringJacobson_eq_maximalIdeal R).ge
  rw [Ideal.smul_top_eq_map,ideal]
  rintro x -
  obtain ⟨r,hr⟩ := res (residue B x)
  obtain ⟨r,rfl⟩ := residue_surjective r
  refine Submodule.mem_sup.mpr ⟨algebraMap R B r,⟨r,rfl⟩,x - algebraMap R B r,?_,by ring⟩
  change x - algebraMap R B r ∈ maximalIdeal B
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  exact hr.symm

private theorem map_normalization_into_trait {R G E L : Type} [CommRing R] [CommRing G]
    [IsDomain G] [IsIntegrallyClosed G] [Field E] [Field L]
    [Algebra R G] [Algebra G E] [IsFractionRing G E] [Algebra R E] [IsScalarTower R G E]
    [Algebra R L] (i : L →ₐ[R] E) :
    ∃ f : integralClosure R L →+* G, ∀ x, algebraMap G E (f x) = i x := by
  let h := algebraMap G E
  have inj := IsFractionRing.injective G E
  let e := RingEquiv.ofBijective h.rangeRestrict
    ⟨fun _ _ eq ↦ inj (congrArg Subtype.val eq),h.rangeRestrict_surjective⟩
  let j := i.toRingHom.comp (integralClosure R L).val.toRingHom
  have mem (x : integralClosure R L) : j x ∈ h.range :=
    (isIntegrallyClosed_iff E).mp ‹IsIntegrallyClosed G› ((x.property.map i).tower_top (A := G))
  let j' := j.codRestrict h.range mem
  exact ⟨e.symm.toRingHom.comp j',fun x ↦ congrArg Subtype.val (e.apply_symm_apply (j' x))⟩

/-- If the original uniformizer stays irreducible and evaluation introduces
no algebraic residue constants, the target generic field contains no new
separable constants. -/
theorem strictTrait_separableConstants {R G K E Ω : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)]
    [CommRing G] [IsDomain G] [IsDiscreteValuationRing G] [Algebra R G]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra G E] [IsFractionRing G E]
    [Algebra R E] [Algebra K E] [IsScalarTower R K E] [IsScalarTower R G E]
    [Field Ω] [Algebra (ResidueField R) Ω] [IsIntegrallyClosedIn (ResidueField R) Ω]
    (ev : G →+* Ω) (value : ∀ r : R, ev (algebraMap R G r) = algebraMap (ResidueField R) Ω (residue R r))
    {π : R} (hπ : Irreducible π) (irr : Irreducible (algebraMap R G π))
    {z : E} (sep : IsSeparable K z) : z ∈ Set.range (algebraMap K E) := by
  let L := IntermediateField.adjoin K {z}
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun r ↦
    IsScalarTower.algebraMap_apply R K E r
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional sep.isIntegral
  have : Algebra.IsSeparable K L := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K E).mpr sep
  let B := integralClosure R L
  obtain ⟨_,_,_,frac⟩ := strictTrait_finiteSeparableNormalization R K L
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  obtain ⟨f,hf⟩ := map_normalization_into_trait (G := G) (IsScalarTower.toAlgHom R L E)
  have comm (r : R) : f (algebraMap R B r) = algebraMap R G r := by
    apply IsFractionRing.injective G E
    rw [hf,← IsScalarTower.algebraMap_apply R G E]
    exact (IsScalarTower.toAlgHom R L E).commutes r
  have inj : Function.Injective (algebraMap R B) := fun a b eq ↦
    IsFractionRing.injective R K ((algebraMap K L).injective (congrArg Subtype.val eq))
  have : IsLocalHom (algebraMap R B) := (algebraMap_isIntegral_iff.mpr
    (inferInstance : Algebra.IsIntegral R B)).isLocalHom inj
  have : Algebra.IsIntegral R (ResidueField B) := Algebra.IsIntegral.trans B
  have : Algebra.IsIntegral (ResidueField R) (ResidueField B) := Algebra.IsIntegral.tower_top R
  obtain ⟨τ,hτ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨e,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ inj).mpr hπ.ne_zero) hτ
  rw [← comm π,he,map_mul,map_pow,irreducible_isUnit_mul (u.isUnit.map f)] at irr
  have one : e = 1 := by_contra fun h ↦ not_irreducible_pow h irr
  rw [one,pow_one] at he
  have irrB : Irreducible (algebraMap R B π) := he ▸ (irreducible_units_mul u).mpr hτ
  have eq : (maximalIdeal R).map (algebraMap R B) = maximalIdeal B := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,
      Ideal.map_span,Set.image_singleton,← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp irrB]
  let g := ev.comp f
  have gπ : g (algebraMap R B π) = 0 := by
    change ev (f (algebraMap R B π)) = 0
    rw [comm,value,(residue_eq_zero_iff π).mpr (show π ∈ maximalIdeal R from hπ.not_isUnit),map_zero]
  let j := Ideal.Quotient.lift (maximalIdeal B) g (by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp irrB]
    intro x hx
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,gπ,zero_mul])
  let i : ResidueField B →ₐ[ResidueField R] Ω :=
    { j with
      commutes' := fun a ↦ by
        obtain ⟨r,rfl⟩ := residue_surjective a
        change ev (f (algebraMap R B r)) = _
        rw [comm,value] }
  have resSurj (x : ResidueField B) : ∃ y, algebraMap (ResidueField R) (ResidueField B) y = x := by
    obtain ⟨y,hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
      ((Algebra.IsIntegral.isIntegral (R := ResidueField R) x).map i)
    exact ⟨y,i.injective ((i.commutes y).trans hy)⟩
  have surj := finite_local_surjective resSurj eq
  let t : L := ⟨z,mem_adjoin_simple_self K z⟩
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective B t
  obtain ⟨a,rfl⟩ := surj a
  obtain ⟨b,rfl⟩ := surj b
  refine ⟨algebraMap R K a / algebraMap R K b,?_⟩
  have ht := congrArg (algebraMap L E) hab
  rw [show algebraMap L E t = z from rfl] at ht
  simpa only [map_div₀,← IsScalarTower.algebraMap_apply] using ht

end DimensionGrowth.EtaleNearbyCycles
