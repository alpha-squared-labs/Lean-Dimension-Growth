/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralTrace
public import Mathlib.RingTheory.Ideal.GoingUp

/-! Reduction of an original additive character over an algebraic closure of
the two-element field. Its characteristic-zero and residual specializations
give comparable primes of the same integral group ring. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients

variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k
local notation "Λ₁" => Level k 1
abbrev ResidualCoeff := AlgebraicClosure (ZMod 2)

/-- A residue character of the given two-adic lift. The inclusion means
that every integral relation among its values survives modulo two. -/
structure CharacterReduction (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) where
  hom : Λ₁ →+* ResidualCoeff
  specializes : RingHom.ker (specialize k ι ψ) ≤ RingHom.ker (hom.comp (modPow k 1))

private theorem modTwo_kernel_dvd (x : Λ) (h : modPow k 1 x = 0) : ∃ y, x = 2*y := by
  have coeff (a : Multiplicative k) : (2:ℤ_[2]) ∣ x.coeff a := by
    have hx : x.coeff a ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 1) := by
      change PadicInt.toZModPow 1 (x.coeff a) = 0
      simpa only [modPow,change,MonoidAlgebra.coeff_mapRingHom,MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using congrArg (fun z : Λ₁ ↦ z.coeff a) h
    simpa only [PadicInt.ker_toZModPow,pow_one,Nat.cast_ofNat,Ideal.mem_span_singleton] using hx
  choose w hw using coeff
  let y : Λ := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm w)
  refine ⟨y,MonoidAlgebra.coeff_injective (Finsupp.ext fun a ↦ ?_)⟩
  simpa [two_mul,y] using hw a

/-- The image algebra of the lifted character is finite over the two-adic
integers. Taking a prime over two and embedding its finite residue field in
the algebraic closure constructs a reduction before any pencil is chosen. -/
theorem characterReduction_exists (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Nonempty (CharacterReduction ι ψ) := by
  let f := MonoidAlgebra.lift ℤ_[2] Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom
  let A := f.range
  have : Module.Finite ℤ_[2] A := Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let b : Λ →+* A := f.rangeRestrict.toRingHom
  have faithful : Function.Injective (algebraMap ℤ_[2] A) := by
    intro a b eq
    have inj : Function.Injective (algebraMap ℤ_[2] Coeff) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[2] ℚ_[2] Coeff]
      exact (algebraMap ℚ_[2] Coeff).injective.comp Subtype.coe_injective
    exact inj (congrArg Subtype.val eq)
  obtain ⟨P,hP,under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A)
    (IsLocalRing.maximalIdeal ℤ_[2]) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp faithful]; exact bot_le)
  let := hP
  let F := A ⧸ P
  let : Field F := Ideal.Quotient.field P
  let toF := (Ideal.Quotient.mk P).comp b
  have over : (2:ℤ_[2]) ∈ P.under ℤ_[2] := by
    rw [under,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  have two : (2:F) = 0 := by
    have h : (2:A) ∈ P := by simpa only [map_ofNat] using ((Ideal.mem_under ℤ_[2] P).mp over)
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have factors : RingHom.ker (modPow k 1) ≤ RingHom.ker toF := by
    intro x hx
    obtain ⟨y,rfl⟩ := modTwo_kernel_dvd x hx
    change toF (2*y) = 0
    rw [map_mul,map_ofNat,two,zero_mul]
  let red := RingHom.liftOfSurjective _ (modPow_surjective (k:=k) 1) ⟨toF,factors⟩
  have compose : red.comp (modPow k 1) = toF := RingHom.liftOfSurjective_comp ..
  have onto : Function.Surjective red := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z,rfl⟩ := f.rangeRestrict_surjective x
    exact ⟨modPow k 1 z,DFunLike.congr_fun compose z⟩
  have : Finite Λ₁ := finite_level k 1
  have : Finite F := Finite.of_surjective _ onto
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr two
  let := ZMod.algebra F 2
  let κ : F →ₐ[ZMod 2] ResidualCoeff := IsAlgClosed.lift
  refine ⟨κ.toRingHom.comp red,?_⟩
  intro x hx
  have van : b x = 0 := Subtype.ext hx
  change κ (red (modPow k 1 x)) = 0
  rw [show red (modPow k 1 x) = toF x from DFunLike.congr_fun compose x]
  simp [toF,van]

/-- Reduction preserves the kernel of the original additive character. Its
values have odd order and the geometric sum of a nonidentity root vanishes. -/
theorem CharacterReduction.universal_eq_one_iff [NeZero (2:k)] {ι : Coeff →+* ℂ} {ψ : AddChar k ℂ}
    (r : CharacterReduction ι ψ) (a : k) :
    r.hom (universal k (ZMod (2^1)) a) = 1 ↔ ψ a = 1 := by
  let u := universal k ℤ_[2] a
  let s := specialize k ι ψ
  let t := r.hom.comp (modPow k 1)
  have val : ι (s u) = ψ a := by rw [show s u = _ from specialize_universal k ι ψ a,twoAdicLift_apply]
  have red : t u = r.hom (universal k (ZMod (2^1)) a) := congrArg r.hom (change_universal k _ a)
  rw [←red]
  constructor
  · intro ha
    by_contra bad
    have nontriv : s u ≠ 1 := fun h ↦ bad (val.symm.trans ((congrArg ι h).trans (map_one ι)))
    have power : (s u) ^ Fintype.card k = 1 := by
      rw [show s u = _ from specialize_universal k ι ψ a,←AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,
        AddChar.map_zero_eq_one]
    let z := ∑ i ∈ Finset.range (Fintype.card k),u^i
    have hz : s z = 0 := by
      change s (∑ i ∈ _,u^i) = _
      rw [map_sum]
      simp_rw [map_pow]
      exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr power))).resolve_right (sub_ne_zero.mpr nontriv)
    have rz : t z = 0 := r.specializes hz
    simp [z,map_sum,map_pow,ha] at rz
    have odd : ringChar k ≠ 2 := fun h ↦ NeZero.ne (2:k) (@CharP.cast_eq_zero k _ 2 (ringChar.of_eq h))
    have dvd := (CharP.cast_eq_zero_iff ResidualCoeff 2 _).mp rz
    have rem := FiniteField.odd_card_of_char_ne_two odd
    omega
  · intro ha
    have su : s u = 1 := ι.injective (by rw [val,map_one,ha])
    have van : t (u-1) = 0 := r.specializes (show s (u-1) = 0 by simp [su])
    exact sub_eq_zero.mp (by simpa only [map_sub,map_one] using van)

end DimensionGrowth.FixedSquareEllipticOpen
