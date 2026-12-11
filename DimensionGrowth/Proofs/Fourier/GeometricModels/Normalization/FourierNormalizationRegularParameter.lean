/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationMarkedCurve
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import Mathlib.RingTheory.Flat.TorsionFree

/-! A reduced marking with separable monic coordinates over a regular
parameter ring is a regular effective Cartier divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S] [IsRegularRing S]

/-- Derives both hypotheses of 0EYH for the reduced mark. The smooth
parameter open in the original application is sufficient, without any
extra hypotheses on the coefficients of the marking. -/
theorem normalizationMark_regularCartier {P : Scheme.{0}} (p : P ⟶ Spec (.of S)) (D : P.IdealSheafData)
    (red : AlgebraicGeometry.IsReduced D.subscheme) (coords : normalizationMarkedLineCoordinates p D) :
    Stacks.Divisors.IsEffectiveCartierDivisor D ∧
    ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z) := by
  have chart (x : P) : ∃ (A : CommRingCat.{0}) (h : Spec A ⟶ P) (_ : Etale h) (v : Spec A) (_ : h v=x)
      (r : A) (_ : r ∈ nonZeroDivisors A) (_ : IsRegularRing (A ⧸ Ideal.span {r})),
      D.comap h=(normalizationChartCut A r).ker := by
    obtain ⟨W,w,wo,z,hz,a,ae,g,mon,sep,_,mark⟩ := coords x
    obtain ⟨A,b,bo,⟨v,hv⟩,_⟩ := Scheme.exists_affine_mem_range_and_range_subset (U:=(⊤:W.Opens))
      (show z ∈ (⊤:W.Opens) from trivial)
    let α := b ≫ a
    let h := b ≫ w
    let : Algebra (S[X]) A := (Spec.preimage α).hom.toAlgebra
    let : Algebra S A := ((algebraMap (S[X]) A).comp (algebraMap S (S[X]))).toAlgebra
    have : IsScalarTower S (S[X]) A := .of_algebraMap_eq' rfl
    have sp : Spec.algebraMap (S[X]) A=α := Spec.map_preimage _
    have ea : Etale (Spec.algebraMap (S[X]) A) := by rw [sp]; dsimp only [α]; infer_instance
    have : Algebra.Etale (S[X]) A :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P:=@Etale)).mp ea)
    let r := algebraMap (S[X]) A g
    have integral : r ∈ nonZeroDivisors A := by
      have inj := Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=A)
        (isRegular_iff_mem_nonZeroDivisors.mp mon.isRegular)
      apply mem_nonZeroDivisors_iff_right.mpr
      intro y hy
      exact inj (by simpa only [Algebra.smul_def,mul_zero,r,mul_comm y] using hy)
    have := normalizationMark_etaleQuotient (A:=A) g mon sep
    have qr : IsRegularRing (A ⧸ Ideal.span {r}) := Algebra.isRegularRing_of_smooth S _
    refine ⟨A,h,inferInstance,v,(congrArg w hv).trans hz,r,integral,qr,?_⟩
    refine Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq _ _
      (Scheme.IdealSheafData.isReduced_subscheme_comap D h red)
      (TameCovers.isReduced_subscheme_ker_specMap_quotient A r qr) (TopologicalSpace.Closeds.ext ?_)
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage,
      TameCovers.coe_support_ker_specMap_quotient]
    change b ⁻¹' (w ⁻¹' (D.support : Set P))=_
    rw [mark]
    change α ⁻¹' ((normalizationLineMark g).support : Set _) = _
    rw [←sp,TameCovers.coe_support_ker_specMap_quotient]
    change PrimeSpectrum.comap (algebraMap (S[X]) A) ⁻¹' _=_
    rw [PrimeSpectrum.preimage_comap_zeroLocus,Set.image_singleton]
  refine ⟨TameCovers.isEffectiveCartierDivisor_of_etale_charts D (fun x ↦ ?_),
    TameCovers.isRegularLocalRing_stalk_of_etale_charts D (fun x ↦ ?_)⟩
  · obtain ⟨A,h,he,v,hv,r,reg,_,eq⟩ := chart x
    exact ⟨A,h,he,v,hv,r,reg,eq⟩
  · obtain ⟨A,h,he,v,hv,r,_,reg,eq⟩ := chart x
    exact ⟨A,h,he,v,hv,r,reg,eq⟩

end DimensionGrowth.Fourier
