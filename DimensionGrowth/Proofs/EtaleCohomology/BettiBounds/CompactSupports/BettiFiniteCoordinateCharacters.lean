/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerWeightedStalkTrace
public import DimensionGrowth.FiniteField
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Character values on the finite field of definition and its extensions,
including the geometric Frobenius trace of the signed character line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory
variable {k L M : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Field M] [Fintype M]
variable [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M]

theorem descendedTraceCharacter_nontrivial (ψ : AddChar k ℂ) (nt : ψ ≠ 1) : extendChar (E := L) ψ ≠ 1 := by
  obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp nt
  obtain ⟨y,hy⟩ := Algebra.trace_surjective k L x
  exact AddChar.ne_one_iff.mpr ⟨y,by simpa [extendChar,hy] using hx⟩

omit [Fintype k] in
theorem descendedTraceCharacter_value (ψ : AddChar k ℂ) (x : M) :
    extendChar (E := L) ψ (Algebra.trace L M x) = ψ (Algebra.trace k M x) :=
  congrArg ψ (Algebra.trace_trace x)

theorem quadraticCharacter_norm [DecidableEq L] [DecidableEq M] (oddL : ringChar L ≠ 2) (oddM : ringChar M ≠ 2) (x : M) :
    quadraticChar L (Algebra.norm L x) = quadraticChar M x := by
  apply MulChar.IsQuadratic.eq_of_eq_coe (quadraticChar_isQuadratic L) (quadraticChar_isQuadratic M) oddM
  have val := congrArg (algebraMap L M) (quadraticChar_eq_pow_of_char_ne_two' oddL (Algebra.norm L x))
  rw [map_intCast,map_pow,FiniteField.algebraMap_norm_eq_pow,← pow_mul] at val
  rw [val,quadraticChar_eq_pow_of_char_ne_two' oddM]
  congr 1
  simp only [Nat.card_eq_fintype_card]
  have inj := Units.map_injective (algebraMap L M).injective
  have dvd := Subgroup.card_dvd_of_injective (Units.map (algebraMap L M).toMonoidHom) inj
  rw [Nat.card_units,Nat.card_units,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at dvd
  have h := Nat.div_mul_cancel dvd
  have odd₀ := Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two oddL)
  have odd₁ := Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two oddM)
  let t := (Fintype.card M - 1) / (Fintype.card L - 1)
  change t * (Fintype.card L - 1) = _ at h
  change t * (Fintype.card L / 2) = _
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    2 * (t * (Fintype.card L / 2)) = t * (2 * (Fintype.card L / 2)) := by ac_rfl
    _ = Fintype.card M - 1 := odd₀ ▸ h
    _ = 2 * (Fintype.card M / 2) := odd₁.symm

/-- Geometric Frobenius on the additive character line is the lift of
the trace-extended character at each residue-field point. -/
theorem finiteModel_additiveFrobenius {A Ω : Type} [CommRing A] [Algebra k A] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω] [Algebra.IsAlgebraic M Ω]
    (r : A) (et : Algebra.Etale A (ArtinSchreierTwist.Cover k r))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (f : A →ₐ[k] M) :
    let T := ArtinSchreierTwist.characterSheaf r et (twoAdicLift ι ψ)
    let Φ := AffineEtaleStalk.geometricPoint (Ω := Ω) f.toRingHom
    let g := AffineEtaleStalk.pointMap f.toRingHom (FiniteField.frobeniusAlgEquivOfAlgebraic M Ω)⁻¹
    ∀ v : (Φ.sheafFiber (A := ModuleCat.{0} Coeff)).obj T, g.sheafFiber.app T v =
      twoAdicLift ι (extendChar (E := L) ψ) (Algebra.trace L M (f r)) • v := by
  dsimp only
  intro v
  rw [ArtinSchreierTwist.characterSheaf_frobenius_smul (Ω := Ω) r et (twoAdicLift ι ψ) f.toRingHom f.commutes v]
  congr 1
  apply ι.injective
  rw [twoAdicLift_apply,twoAdicLift_apply,descendedTraceCharacter_value]
  rfl

/-- On every extension point the actual signed character line has the
trace and norm character of the finite field of definition. -/
theorem finiteModel_signedFrobenius [DecidableEq L] [DecidableEq M]
    {A Ω : Type} [CommRing A] [Algebra k A] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω] [Algebra.IsAlgebraic M Ω]
    (r u : A) (et : Algebra.Etale A (ArtinSchreierTwist.Cover k r)) (eu : Algebra.Etale A (KummerSign.Cover u))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (f : A →ₐ[k] M) (unit : IsUnit u) (oddL : ringChar L ≠ 2) (oddM : ringChar M ≠ 2) :
    let T := ArtinSchreierTwist.characterSheaf r et (twoAdicLift ι ψ) ⊗ KummerSign.signSheaf u eu Coeff
    let Φ := AffineEtaleStalk.geometricPoint (Ω := Ω) f.toRingHom
    let g := AffineEtaleStalk.pointMap f.toRingHom (FiniteField.frobeniusAlgEquivOfAlgebraic M Ω)⁻¹
    ι (LinearMap.trace Coeff ((Φ.sheafFiber (A := ModuleCat.{0} Coeff)).obj T) (g.sheafFiber.app T).hom) =
      extendChar (E := L) ψ (Algebra.trace L M (f r)) * (quadraticChar L (Algebra.norm L (f u)) : ℂ) := by
  dsimp only
  rw [descendedTraceCharacter_value,quadraticCharacter_norm oddL oddM]
  rw [KummerSign.weightedStalk_frobeniusTrace r u et eu (twoAdicLift ι ψ) f unit oddM,map_mul,twoAdicLift_apply,map_intCast]

end DimensionGrowth.BettiPhaseGraph
