/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformReducedPhaseBoundary
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Localization.Integral

/-! A bounded parameter cut separates the vanishing and nonvanishing of
a polynomial on a family of phase roots. Powers and denominators descend
from the fraction field, so the separation commutes with arbitrary base
change, even in small characteristic. -/
@[expose] public noncomputable section
open Polynomial PrimeSpectrum Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A polynomial identity witnessing that the zero locus of f is clopen
among the roots of g wherever c is invertible. -/
def phaseRootSeparation {R : Type} [CommRing R] (g f : Polynomial R) (c : R) : Prop :=
  ∃ (n : ℕ) (B D : Polynomial R), C c * f^n = B * f^(n+1) + D*g

theorem phaseRootSeparation_map {R S : Type} [CommRing R] [CommRing S]
    {g f : Polynomial R} {c : R} (h : phaseRootSeparation g f c) (φ : R →+* S) :
    phaseRootSeparation (g.map φ) (f.map φ) (φ c) := by
  obtain ⟨n,B,D,eq⟩ := h
  exact ⟨n,B.map φ,D.map φ,by simpa only [Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_add] using congrArg (Polynomial.map φ) eq⟩

private theorem fieldRootSeparation {K : Type} [Field K] (g f : Polynomial K) (nz : g ≠ 0) :
    phaseRootSeparation g f 1 := by
  classical
  let q := g * C g.leadingCoeff⁻¹
  have mon : q.Monic := monic_mul_leadingCoeff_inv nz
  let := mon.finite_adjoinRoot
  let : IsArtinianRing (AdjoinRoot q) := IsArtinianRing.of_finite K _
  let π := AdjoinRoot.mk q
  obtain ⟨n,b,hb⟩ := IsArtinian.exists_pow_succ_smul_dvd (π f) (1 : AdjoinRoot q)
  obtain ⟨B,rfl⟩ := AdjoinRoot.mk_surjective b
  have zero : π (f^n - B*f^(n+1)) = 0 := by
    rw [map_sub,map_pow,map_mul,map_pow,sub_eq_zero,mul_comm]
    simpa only [smul_eq_mul,mul_one] using hb.symm
  obtain ⟨t,ht⟩ := (dvd_mul_right g (C g.leadingCoeff⁻¹)).trans (AdjoinRoot.mk_eq_zero.mp zero)
  refine ⟨n,B,t,?_⟩
  rw [C_1,one_mul,mul_comm t g,←ht]
  abel

/-- Stable powers in the finite Artinian generic root algebra supply a
single nonzero denominator in the original domain. -/
theorem phaseRootSeparation_onOpen {R : Type} [CommRing R] [IsDomain R]
    (g f : Polynomial R) (nz : g ≠ 0) : ∃ c : R,c ≠ 0 ∧ phaseRootSeparation g f c := by
  let K := FractionRing R
  let ι := algebraMap R K
  have inj := IsFractionRing.injective R K
  obtain ⟨n,B,D,h⟩ := fieldRootSeparation (g.map ι) (f.map ι) ((Polynomial.map_ne_zero_iff inj).mpr nz)
  rw [C_1,one_mul] at h
  have clear (a : Polynomial K) : ∃ d : R, d ≠ 0 ∧ ∃ b : Polynomial R,b.map ι = C (ι d) * a := by
    obtain ⟨d,mem,eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
    rw [←IsScalarTower.algebraMap_smul K d a,Polynomial.smul_eq_C_mul] at eq
    exact ⟨d,nonZeroDivisors.ne_zero mem,_,eq⟩
  obtain ⟨u,nu,B',hB⟩ := clear B
  obtain ⟨v,nv,D',hD⟩ := clear D
  refine ⟨u*v,mul_ne_zero nu nv,n,C v*B',C u*D',Polynomial.map_injective ι inj ?_⟩
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_add,map_mul,hB,hD]
  linear_combination C (ι u) * C (ι v) * h

/-- The distinguished open of f is clopen in every algebra on which g
vanishes and c is a unit. This includes the reduced root scheme. -/
theorem phaseRootSeparation_isClopen {R A : Type} [CommRing R] [CommRing A]
    {g f : Polynomial R} {c : R} (h : phaseRootSeparation g f c) (ψ : Polynomial R →+* A)
    (zero : ψ g = 0) (unit : IsUnit (ψ (C c))) : IsClopen (basicOpen (ψ f) : Set (PrimeSpectrum A)) := by
  obtain ⟨n,B,D,eq⟩ := h
  let z := ψ (C c) - ψ B * ψ f
  have vanish : z * (ψ f)^n = 0 := by
    have he := congrArg ψ eq
    simp only [map_mul,map_pow,map_add,zero,mul_zero,add_zero,pow_succ] at he
    dsimp [z]
    linear_combination he
  have comp : (basicOpen (ψ f) : Set (PrimeSpectrum A)) = zeroLocus {z} := by
    ext x
    change ψ f ∉ x.asIdeal ↔ ({z} : Set A) ⊆ (x.asIdeal : Set A)
    rw [Set.singleton_subset_iff]
    constructor
    · intro hf
      exact (x.isPrime.mem_or_mem (vanish ▸ x.asIdeal.zero_mem)).resolve_right
        (fun hn ↦ hf (x.isPrime.mem_of_pow_mem n hn))
    · intro hz hf
      apply x.asIdeal.notMem_of_isUnit unit
      simpa only [z,sub_add_cancel] using x.asIdeal.add_mem hz (x.asIdeal.mul_mem_left (ψ B) hf)
  exact ⟨comp.symm ▸ isClosed_zeroLocus _, (basicOpen _).isOpen⟩

end DimensionGrowth.Fourier
