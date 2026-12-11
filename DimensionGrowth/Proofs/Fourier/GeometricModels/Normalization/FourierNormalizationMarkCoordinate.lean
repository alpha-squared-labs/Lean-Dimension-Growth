/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformMarkedNormalization
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Comparing the parameter in a chart of Stacks 0EYH with the
original relative finite étale marked divisor. -/
@[expose] public noncomputable section
open Polynomial AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S A : Type} [CommRing S] [CommRing A]

/-- Two reduced principal equations with the same support differ by
a unit when the first is a nonzerodivisor. The ring may be disconnected. -/
theorem normalizationMark_unit (φ t : A) (regular : φ ∈ nonZeroDivisors A)
    (rφ : (Ideal.span {φ}).IsRadical) (rt : (Ideal.span {t}).IsRadical)
    (support : PrimeSpectrum.zeroLocus {φ}=PrimeSpectrum.zeroLocus {t}) :
    ∃ u : Aˣ, φ=(u:A)*t := by
  have eq : Ideal.span {φ}=Ideal.span {t} := by
    rw [←rφ.radical,←rt.radical,←PrimeSpectrum.zeroLocus_eq_iff]
    simpa only [PrimeSpectrum.zeroLocus_span] using support
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (eq ▸ Ideal.mem_span_singleton_self φ)
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (eq.symm ▸ Ideal.mem_span_singleton_self t)
  have cancel := (isRegular_iff_mem_nonZeroDivisors.mpr regular).1
  have inv : u*v=1 := cancel (by calc
    φ*(u*v) = (φ*v)*u := by ring
    _ = φ := by rw [←hv,←hu]
    _ = φ*1 := by simp)
  exact ⟨⟨u,v,inv,(mul_comm v u).trans inv⟩,hu.trans (mul_comm ..)⟩

variable [Algebra S A] [Algebra (S[X]) A] [IsScalarTower S (S[X]) A] [Algebra.Etale (S[X]) A]
local notation "t₀" g:arg => algebraMap (S[X]) A g

/-- Étale change of chart of the parameter line preserves the relative
étaleness of its marked divisor. Applies to arbitrary test algebras. -/
theorem normalizationMark_etaleQuotient (g : S[X]) (mon : g.Monic) (sep : g.Separable) :
    Algebra.Etale S (A ⧸ Ideal.span {t₀ g}) := by
  let I := Ideal.span {g}
  let B := S[X] ⧸ I
  let J := I.map (algebraMap (S[X]) A)
  have eq : J=Ideal.span {t₀ g} := by simp [J,I,Ideal.map_span]
  have et : Algebra.Etale S B := mon.etale_adjoinRoot_iff.mpr sep
  have : Algebra.Etale B (A ⧸ J) :=
    Algebra.Etale.of_equiv (A:=B ⊗[S[X]] A) (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have : Algebra.Etale S (A ⧸ J) := Algebra.Etale.comp S B _
  rwa [←eq]

/-- On an étale normalization chart a reduced local equation cutting
out exactly the preimage of the original marked scheme has the original
equation as a unit multiple. Its own quotient is étale over the base. -/
theorem normalizationMark_compare [IsReduced S] (g : S[X]) (mon : g.Monic) (sep : g.Separable)
    (φ : A) (regular : φ ∈ nonZeroDivisors A) (quot : IsReduced (A ⧸ Ideal.span {φ}))
    (support : PrimeSpectrum.zeroLocus {φ}=PrimeSpectrum.zeroLocus {t₀ g}) :
    (∃ u : Aˣ, φ=(u:A)*(t₀ g)) ∧ Algebra.Etale S (A ⧸ Ideal.span {φ}) := by
  have et := normalizationMark_etaleQuotient (A:=A) g mon sep
  have red : IsReduced (A ⧸ Ideal.span {t₀ g}) := Algebra.isReduced_of_smooth S _
  obtain ⟨u,h⟩ := normalizationMark_unit φ (t₀ g) regular
    ((Ideal.isRadical_iff_quotient_reduced _).mpr quot) ((Ideal.isRadical_iff_quotient_reduced _).mpr red) support
  refine ⟨⟨u,h⟩,?_⟩
  rw [h,Ideal.span_singleton_mul_left_unit u.isUnit]
  exact et

end DimensionGrowth.Fourier
