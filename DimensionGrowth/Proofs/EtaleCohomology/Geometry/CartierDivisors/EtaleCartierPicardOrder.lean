/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The local order of a Cartier divisor on a regular curve. A local
extension that preserves the maximal ideal does not change this order,
even when the fraction fields or the residue fields differ. -/

@[expose] public noncomputable section
namespace DimensionGrowth.EtaleCompactSections

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The normalized integer order, on the nonzero rational functions. -/
def cartierLocalOrder : Additive Kˣ →+ ℤ where
  toFun x := WithZero.log (Ring.ordFrac R x.toMul.val)
  map_zero' := by simp
  map_add' x y := by
    change WithZero.log (Ring.ordFrac R (x.toMul.val * y.toMul.val)) = _
    rw [map_mul, WithZero.log_mul ((map_ne_zero _).mpr x.toMul.ne_zero)
      ((map_ne_zero _).mpr y.toMul.ne_zero)]

theorem cartierLocalOrder_unit_iff (x : Additive Kˣ) :
    cartierLocalOrder R K x = 0 ↔ x ∈ (Units.map (algebraMap R K).toMonoidHom).toAdditive.range := by
  change WithZero.log (Ring.ordFrac R x.toMul.val) = 0 ↔ _
  have nonzero : Ring.ordFrac R x.toMul.val ≠ 0 := (map_ne_zero _).mpr x.toMul.ne_zero
  have h := WithZero.exp_log nonzero
  constructor
  · intro hz
    rw [hz, WithZero.exp_zero] at h
    have mem : x.toMul.val ∈ MonoidHom.mker (Ring.ordFrac R) := MonoidHom.mem_mker.mpr h.symm
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at mem
    obtain ⟨b,hb,hu⟩ := mem
    obtain ⟨u,rfl⟩ := (IsUnit.mem_submonoid_iff b).mp hb
    exact ⟨Additive.ofMul u, Units.ext hu⟩
  · rintro ⟨a,rfl⟩
    change WithZero.log (Ring.ordFrac R (algebraMap R K a.toMul.val)) = 0
    rw [Ring.ordFrac_of_isUnit a.toMul.isUnit,WithZero.log_one]

theorem cartierLocalOrder_surjective : Function.Surjective (cartierLocalOrder R K) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let p := Additive.ofMul (Units.mk0 (algebraMap R K π) (by simpa using hπ.ne_zero))
  have hp : cartierLocalOrder R K p = 1 := by
    change WithZero.log (Ring.ordFrac R (algebraMap R K π)) = 1
    rw [Ring.ordFrac_irreducible hπ, WithZero.log_exp]
  intro n
  exact ⟨n • p, by rw [map_zsmul,hp,smul_eq_mul,mul_one]⟩

/-- At a discrete valuation ring the entire local divisor group is ℤ. -/
def cartierLocalDivisorEquiv :
    Additive Kˣ ⧸ (Units.map (algebraMap R K).toMonoidHom).toAdditive.range ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (AddSubgroup.ext fun x ↦ (cartierLocalOrder_unit_iff R K x).symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (cartierLocalOrder R K)
        (cartierLocalOrder_surjective R K))

@[simp] theorem cartierLocalDivisorEquiv_mk (x : Additive Kˣ) :
    cartierLocalDivisorEquiv R K (QuotientAddGroup.mk x) = cartierLocalOrder R K x := rfl

variable {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R S]
  (g : K →+* L) (over : ∀ a : R, g (algebraMap R K a) = algebraMap S L (algebraMap R S a))

include over

/-- Pullback of local Cartier equations preserves their multiplicities
when the extended maximal ideal is the maximal ideal of the target. -/
theorem cartierLocalOrder_map
    (unram : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S)
    (x : Additive Kˣ) :
    cartierLocalOrder S L ((Units.map g.toMonoidHom).toAdditive x) = cartierLocalOrder R K x := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hs : Irreducible (algebraMap R S π) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← unram, hπ.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨n,u,hx⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ x.toMul.ne_zero
  rw [Units.smul_def, Algebra.smul_def] at hx
  change WithZero.log (Ring.ordFrac S (g x.toMul.val)) = WithZero.log (Ring.ordFrac R x.toMul.val)
  rw [hx, map_mul, map_zpow₀, over, over, map_mul, map_mul, map_zpow₀, map_zpow₀,
    Ring.ordFrac_of_isUnit (u.isUnit.map (algebraMap R S)), Ring.ordFrac_of_isUnit u.isUnit,
    Ring.ordFrac_irreducible hs, Ring.ordFrac_irreducible hπ]

/-- In particular the same integer labels the divisor after an essentially
finite-type unramified local change of discrete valuation rings. -/
theorem cartierLocalOrder_etale [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [IsLocalHom (algebraMap R S)] (x : Additive Kˣ) :
    cartierLocalOrder S L ((Units.map g.toMonoidHom).toAdditive x) = cartierLocalOrder R K x :=
  cartierLocalOrder_map R K g over Algebra.FormallyUnramified.map_maximalIdeal x

end DimensionGrowth.EtaleCompactSections
