/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.GeometricallyIntegral.FibrewiseDensity

/-! The closure of a principal open in an affine family. On a dense
open of the integral parameter space, forming its affine schematic
closure commutes with passage to each field-valued fibre. -/
public noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type} [CommRing B]

theorem awayKernel_iff (g x : B) :
    x ∈ RingHom.ker (algebraMap B (Localization.Away g)) ↔ ∃ n : ℕ, g^n * x = 0 := by
  rw [RingHom.mem_ker,IsLocalization.map_eq_zero_iff (Submonoid.powers g)]
  constructor
  · rintro ⟨⟨v, n, rfl⟩, z⟩
    exact ⟨n, z⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨_, n, rfl⟩, h⟩

private theorem quotient_regular (g : B) :
    let J := RingHom.ker (algebraMap B (Localization.Away g))
    Ideal.Quotient.mk J g ∈ (B ⧸ J)⁰ := by
  intro J
  let f := algebraMap B (Localization.Away g)
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  apply f.kerLift_injective
  rw [map_zero]
  apply (IsLocalization.Away.algebraMap_isUnit g).mul_right_eq_zero.mp
  change f.kerLift ((Ideal.Quotient.mk J) g) * f.kerLift x = 0
  simpa only [map_mul, map_zero] using congrArg f.kerLift hx

variable (A : Type) [CommRing A] [IsDomain A] [Algebra A B] [Algebra.FiniteType A B]

/-- A regular element of a finite type algebra over a domain stays
regular in all field fibres over one nonempty parameter open. -/
theorem regular_in_fibres (g : B) (hg : g ∈ B⁰) :
    ∃ h : A, h ≠ 0 ∧ ∀ (L : Type) [Field L] [Algebra A L], algebraMap A L h ≠ 0 →
      (1 : L) ⊗ₜ[A] g ∈ (L ⊗[A] B)⁰ := by
  let K := FractionRing A
  let v (_ : Fin 1) := g
  have inj : Function.Injective (bigPhi (M := B) 1 v) :=
    (bigPhi_injective_iff_commonAnnihilator ..).mpr fun x hx ↦ (mem_nonZeroDivisors_iff_left.mp hg x) (hx 0)
  have frac := (injective_bigPhi_tmul_iff (A := A) v K).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap _ inj)
  obtain ⟨h,hn,good⟩ := Algebra.exists_ne_zero_injective_bigPhi_tmul_of_algebraMap_ne_zero v K
    (IsFractionRing.injective A K) frac
  refine ⟨h,hn,fun L _ _ hL ↦ mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_⟩
  exact (bigPhi_injective_iff_commonAnnihilator ..).mp (good L hL) x (fun _ ↦ hx)

/-- On a single parameter open, the ideal defining the closure of the
principal open specializes to the ideal of its closure in every field
fibre. No reducedness of the fibres is required. -/
theorem principalOpenClosure_generic (g : B) :
    let J := RingHom.ker (algebraMap B (Localization.Away g))
    ∃ h : A, h ≠ 0 ∧ ∀ (L : Type) [Field L] [Algebra A L], algebraMap A L h ≠ 0 →
      let i := Algebra.TensorProduct.includeRight (A := L) (R := A) (B := B)
      RingHom.ker (algebraMap (L ⊗[A] B) (Localization.Away (i g))) = J.map i := by
  intro J
  let u := Ideal.Quotient.mk J g
  obtain ⟨h,hn,good⟩ := regular_in_fibres A u (quotient_regular g)
  refine ⟨h,hn,?_⟩
  intro L _ _ hL i
  let I := J.map i
  let q := Ideal.Quotient.mk I
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := A) L B L J
  have reg : q (i g) ∈ ((L ⊗[A] B) ⧸ I)⁰ := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    apply e.symm.injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff_left.mp (good L hL) _)
    change e.symm (q (i g)) * e.symm x = 0
    simpa only [map_mul, map_zero] using congrArg e.symm hx
  apply le_antisymm
  · intro x hx
    obtain ⟨n,hn⟩ := (awayKernel_iff (i g) x).mp hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact mem_nonZeroDivisors_iff_left.mp (pow_mem reg n) _ (by simpa only [map_pow,map_mul,map_zero] using congrArg q hn)
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨n,hx⟩ := (awayKernel_iff g x).mp hx
    exact (awayKernel_iff (i g) (i x)).mpr ⟨n,by simpa only [map_pow,map_mul,map_zero] using congrArg i hx⟩

/-- Set-theoretic version on all prime points of the fibre. -/
theorem principalOpenClosure_generic_zeroLocus (g : B) :
    let J := RingHom.ker (algebraMap B (Localization.Away g))
    ∃ h : A, h ≠ 0 ∧ ∀ (L : Type) [Field L] [Algebra A L], algebraMap A L h ≠ 0 →
      let i := Algebra.TensorProduct.includeRight (A := L) (R := A) (B := B)
      closure (PrimeSpectrum.basicOpen (i g) : Set (PrimeSpectrum (L ⊗[A] B))) =
        PrimeSpectrum.zeroLocus (J.map i : Ideal (L ⊗[A] B)) := by
  intro J
  obtain ⟨h,hn,eq⟩ := principalOpenClosure_generic A g
  refine ⟨h,hn,fun L _ _ hL ↦ ?_⟩
  intro i
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (i g)) (i g),
    PrimeSpectrum.closure_range_comap,eq L hL]

end DimensionGrowth.BettiPhaseGraph
