/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierDecompositionField
public import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.Basic
public import TauCeti.RingTheory.LocalRing.FixedPoints.Basic

/-! Herbrand restriction at a prolongation of a discrete valuation, using
the density of the intermediate field in its decomposition field. -/

public noncomputable section
open IsLocalRing TauCeti.IsLocalRing
open scoped WithZero Pointwise
namespace DimensionGrowth.Fourier
set_option quotPrecheck false

variable (F E L : Type*) [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L]
    [Algebra F L] [IsScalarTower F E L] [Normal F E] (O : ValuationSubring L)
local notation "baseRing" => O.comap (algebraMap F L)
local notation "V" => O.comap (algebraMap E L)
local notation "G" => O.decompositionSubgroup F
local notation "res" => decompositionRestriction F E L O
local notation "H" => (res).ker
local notation "B" => IntermediateField.fixedField (O.decompositionSubgroup E)

private theorem fixes_iff (x : L) :
    (∀ g : H, g.val.val x = x) ↔ x ∈ B := by
  constructor
  · intro hx g
    let t := g.val.restrictScalars F
    have ht : t ∈ G := by
      change t • O = O
      exact g.property
    have hres : res ⟨t, ht⟩ = 1 := by
      apply Subtype.ext
      ext a
      apply (algebraMap E L).injective
      exact ((t.restrictNormal_commutes E a).trans (g.val.commutes a))
    exact hx ⟨⟨t,ht⟩, hres⟩
  · intro hx h
    let g : Gal(L/F) := h.val.val
    have he : ∀ a : E, g (algebraMap E L a) = algebraMap E L a := by
      intro a
      have eq := congrArg (fun t : (V).decompositionSubgroup F ↦ t.val a)
        (show res h.val = 1 from h.property)
      exact (g.restrictNormal_commutes E a).symm.trans (congrArg (algebraMap E L) eq)
    let σ : Gal(L/E) := AlgEquiv.ofCommutes g.toRingEquiv he
    have hσ : σ ∈ O.decompositionSubgroup E := by
      change σ • O = O
      exact h.val.property
    exact hx ⟨σ,hσ⟩

local instance baseAlgebra : Algebra baseRing O := (placeInclusion (F := F) O).toAlgebra
local instance smulPlace : SMulCommClass G baseRing O := ⟨fun g a x ↦ Subtype.ext (by
  change g.val (algebraMap F L a.val * x.val) = algebraMap F L a.val * g.val x.val
  rw [map_mul, g.val.commutes])⟩

local notation "T" => FixedPoints.subalgebra baseRing O H
local notation "W" => O.comap (algebraMap B L)

private def fixedPlaceEquiv : T ≃+* W where
  toFun z := ⟨⟨z.val.val, (fixes_iff F E L O z.val.val).1
    (fun h ↦ congrArg Subtype.val (z.property h))⟩, z.val.property⟩
  invFun z := ⟨⟨z.val.val, z.property⟩, fun h ↦ Subtype.ext ((fixes_iff F E L O z.val.val).2 z.val.property h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- At a normalized prolongation in a normal finite tower, the intermediate
valuation ring and the kernel-fixed integer ring have isomorphic reductions
at every precision. This identifies the lower filtrations for the quotient action. -/
private theorem quotient_lower (v : Valuation L ℤᵐ⁰) (nv : Function.Surjective v)
    (hv : v.valuationSubring = O) [FiniteDimensional E L] [IsGalois E L]
    [IsDiscreteValuationRing V] [Normal F L] (i : ℤ) :
    let e := QuotientGroup.quotientKerEquivOfSurjective (res)
      (decompositionRestriction_surjective F E L O)
    ramificationGroup ((V).decompositionSubgroup F) (V) i =
      (ramificationGroup (G ⧸ H) T i).comap e.symm.toMonoidHom := by
  subst O
  let O := v.valuationSubring
  let ρ := decompositionRestriction F E L O
  let e := QuotientGroup.quotientKerEquivOfSurjective ρ (decompositionRestriction_surjective F E L O)
  let r := fixedPlaceEquiv F E L O
  let lowerRing := O.comap (algebraMap E L)
  let mid := IntermediateField.fixedField (O.decompositionSubgroup E)
  let midRing := O.comap (algebraMap mid L)
  let inc : lowerRing →+* midRing := placeInclusion (F := E) midRing
  let f := r.symm.toRingHom.comp inc
  have transfer (n : ℕ) :
      (maximalIdeal _ ^ n).comap r.symm.toRingHom = maximalIdeal midRing ^ n := by
    change (maximalIdeal _ ^ n).comap (r.symm : _ ≃+* _) = _
    rw [← Ideal.map_symm, Ideal.map_pow, map_ringEquiv_maximalIdeal]
  obtain ⟨contract, approx⟩ := decompositionFixed_powers (F := E) v nv
  apply ramificationGroup_eq_comap_of_comap_maximalIdeal_pow e.symm.toMonoidHom f
  · intro g x
    obtain ⟨h,rfl⟩ := decompositionRestriction_surjective F E L O g
    have lift : e.symm (ρ h) = QuotientGroup.mk' ρ.ker h :=
      e.injective (e.apply_symm_apply _)
    change f ((ρ h) • x) = e.symm (ρ h) • f x
    rw [lift]
    exact Subtype.ext (Subtype.ext (h.val.restrictNormal_commutes E x.val))
  · intro n
    change (maximalIdeal _ ^ n).comap (r.symm.toRingHom.comp inc) = _
    rw [← Ideal.comap_comap, transfer]
    exact contract n
  · intro n y
    obtain ⟨x,hx⟩ := approx n (r y)
    refine ⟨x,?_⟩
    change r y - inc x ∈ maximalIdeal midRing ^ n at hx
    rw [← transfer] at hx
    change r.symm (r y - inc x) ∈ maximalIdeal _ ^ n at hx
    change y - r.symm (inc x) ∈ maximalIdeal _ ^ n
    simpa only [map_sub, RingEquiv.symm_apply_apply] using hx

/-- Herbrand restriction for the decomposition groups of a finite normal
tower at a geometric discrete place. The base valuation need not be henselian. -/
theorem geometricUpper_map_restriction (v : Valuation L ℤᵐ⁰) (nv : Function.Surjective v)
    (hv : v.valuationSubring = O) [FiniteDimensional F L] [FiniteDimensional E L] [IsGalois E L]
    [Normal F L] [IsDiscreteValuationRing O] [IsDiscreteValuationRing V]
    [IsAlgClosed (ResidueField baseRing)] (t : ℝ) :
    (upperRamificationGroup G O t).map (res) = upperRamificationGroup ((V).decompositionSubgroup F) V t := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (res) (decompositionRestriction_surjective F E L O)
  have : IsLocalHom (algebraMap baseRing O) := inferInstanceAs (IsLocalHom (placeInclusion (F := F) O))
  have onto : Function.Surjective (algebraMap (ResidueField baseRing) (ResidueField O)) :=
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ (placeResidueMap_isIntegral (F := F) O)).surjective
  have : Algebra.IsSeparable (ResidueField baseRing) (ResidueField O) :=
    ⟨onto.forall.mpr fun a ↦ isSeparable_algebraMap a⟩
  have : FaithfulSMul G O := ⟨fun {g h} eq ↦ Subtype.ext (AlgEquiv.ext fun a ↦
    DFunLike.congr_fun (IsFractionRing.ringHom_ext (A := O) (f1 := g.val.toRingHom)
      (f2 := h.val.toRingHom) (fun x ↦ congrArg Subtype.val (eq x))) a)⟩
  have upper := upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap e.symm.bijective
    (quotient_lower F E L O v nv hv) t
  change (upperRamificationGroup G O t).map (e.toMonoidHom.comp (QuotientGroup.mk' H)) = _
  rw [← Subgroup.map_map, map_mk'_upperRamificationGroup (baseRing) (H), upper]
  exact Subgroup.map_equiv_eq_comap_symm e _

end DimensionGrowth.Fourier
