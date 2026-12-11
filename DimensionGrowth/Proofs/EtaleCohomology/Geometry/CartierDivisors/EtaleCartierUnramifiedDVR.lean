/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicardOrder
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! Elementary descent from a Zariski DVR to its essentially étale
local extensions. Krull intersection supplies the π-adic factorization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EtaleCompactSections

/-- A nonunit whose powers represent every nonzero element of a domain is irreducible. -/
theorem cartier_irreducible_of_powers {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (p0 : p ≠ 0) (pu : ¬ IsUnit p)
    (all : ∀ {x : R}, x ≠ 0 → ∃ n : ℕ, Associated (p^n) x) : Irreducible p := by
  refine ⟨pu,?_⟩
  intro a b h
  by_contra! ⟨an,bn⟩
  have step {v : R} (hv : v ≠ 0) (un : ¬ IsUnit v) : p ∣ v := by
    obtain ⟨n,hn⟩ := all hv
    cases n with
    | zero => exact (un (hn.isUnit (by simp))).elim
    | succ n => exact (dvd_pow_self p (Nat.succ_ne_zero _)).trans hn.dvd
  obtain ⟨a',ha⟩ := step (fun h₀ ↦ p0 (by simpa [h₀] using h)) an
  obtain ⟨b',hb⟩ := step (fun h₀ ↦ p0 (by simpa [h₀] using h)) bn
  have eq : p * 1 = p * (p * (a' * b')) := by calc
    p * 1 = a * b := (mul_one p).trans h
    _ = p * (p * (a' * b')) := by rw [ha,hb]; ring
  exact pu (isUnit_of_dvd_one ⟨_,mul_left_cancel₀ p0 eq⟩)

/-- A domain with one nonunit whose powers account for every nonzero
element up to units is a discrete valuation ring. -/
theorem cartier_discreteValuation_of_powers {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (p0 : p ≠ 0) (pu : ¬ IsUnit p)
    (all : ∀ {x : R}, x ≠ 0 → ∃ n : ℕ, Associated (p^n) x) : IsDiscreteValuationRing R :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p,cartier_irreducible_of_powers p0 pu all,all⟩

private theorem powers_in_principal_local_ring {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {p : S} (gen : IsLocalRing.maximalIdeal S = Ideal.span {p})
    {x : S} (hx : x ≠ 0) : ∃ n : ℕ, Associated (p^n) x := by
  classical
  let m := IsLocalRing.maximalIdeal S
  have ex : ∃ n : ℕ, x ∉ m^n := by
    by_contra! h
    have : x ∈ ⨅ n : ℕ, m^n := (Submodule.mem_iInf _).mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal S).ne_top] at this
    exact hx this
  have P := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero => simp [eq] at P
  | succ n =>
    have mem := not_not.mp (Nat.find_min ex (show n < Nat.find ex by omega))
    change x ∈ (IsLocalRing.maximalIdeal S)^n at mem
    rw [gen,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mem
    obtain ⟨u,hu⟩ := mem
    have unit : IsUnit u := by
      by_contra h
      have um : u ∈ m := h
      apply P
      rw [eq,hu,pow_succ]
      exact Ideal.mul_mem_mul (by change p^n ∈ (IsLocalRing.maximalIdeal S)^n; rw [gen,Ideal.span_singleton_pow]; exact Ideal.subset_span (by simp)) um
    exact ⟨n,unit.unit,hu.symm⟩

/-- An essentially finite type, flat unramified local extension of a DVR
is a domain and a DVR, and the extended uniformizer remains irreducible. -/
theorem cartier_unramifiedLocalDVR {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Module.Flat R S]
    [Algebra.FormallyUnramified R S] {π : R} (hπ : Irreducible π) :
    ∃ (_ : IsDomain S) (_ : IsDiscreteValuationRing S), Irreducible (algebraMap R S π) := by
  have := Algebra.EssFiniteType.isNoetherianRing R S
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  let p := algebraMap R S π
  have p0 : p ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr hπ.ne_zero
  have pu : ¬ IsUnit p := fun h ↦ hπ.not_isUnit (isUnit_of_map_unit _ _ h)
  have gen : IsLocalRing.maximalIdeal S = Ideal.span {p} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R),hπ.maximalIdeal_eq,Ideal.map_span,Set.image_singleton]
  have all := fun {v : S} (hv : v ≠ 0) ↦ powers_in_principal_local_ring gen hv
  have reg : p ∈ nonZeroDivisors S := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro b hb
    have h : IsSMulRegular S π := Module.Flat.isSMulRegular_of_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero)
    exact h (by simpa [Algebra.smul_def,p] using hb : π • b = π • (0 : S))
  have : NoZeroDivisors S := by
    constructor
    intro a b hab
    by_contra! ⟨ha,hb⟩
    obtain ⟨n,u,hu⟩ := all ha
    have ha' : a ∈ nonZeroDivisors S := hu ▸ (nonZeroDivisors S).mul_mem
      ((nonZeroDivisors S).pow_mem reg n) (u.isUnit.mem_nonZeroDivisors)
    exact hb (mem_nonZeroDivisors_iff_left.mp ha' b hab)
  have : IsDomain S := NoZeroDivisors.to_isDomain _
  exact ⟨inferInstance,cartier_discreteValuation_of_powers p0 pu all,cartier_irreducible_of_powers p0 pu all⟩

end DimensionGrowth.EtaleCompactSections
