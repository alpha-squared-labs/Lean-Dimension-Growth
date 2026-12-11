/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKernelReduction
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! At a fixed embedding every nontrivial additive character of the finite field
generates the same integral subalgebra. Its binary-power quotients provide coefficient
rings for the entire tower without choosing a character. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ)

/-- Every character of a finite field is a scalar translate of any fixed
nontrivial additive character, so its lifted values belong to the latter order. -/
theorem characterOrder_le_of_nontrivial (ψ χ : AddChar k ℂ) (hχ : χ ≠ 1) :
    characterOrder ι ψ ≤ characterOrder ι χ := by
  have bij := (Fintype.bijective_iff_injective_and_card χ.mulShift).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hχ),AddChar.card_eq.symm⟩
  obtain ⟨a,ha⟩ := bij.surjective ψ
  rintro z ⟨y,rfl⟩
  let f := MonoidAlgebra.lift ℤ_[2] Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom
  change f y ∈ characterOrder ι χ
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.lift_of]
    have eq : twoAdicLift ι ψ g.toAdd = twoAdicLift ι χ (a * g.toAdd) := by
      apply ι.injective
      rw [twoAdicLift_apply,twoAdicLift_apply]
      exact (DFunLike.congr_fun ha _).symm
    change twoAdicLift ι ψ g.toAdd ∈ characterOrder ι χ
    rw [eq]
    exact ⟨universal k ℤ_[2] _,specialize_universal k ι χ _⟩
  | add u v hu hv => rw [map_add]; exact (characterOrder ι χ).add_mem hu hv
  | smul r u hu => rw [map_smul]; exact (characterOrder ι χ).smul_mem hu r

/-- Equality inside the fixed ambient coefficient field, for the two original characters. -/
theorem characterOrder_eq_of_nontrivial (ψ χ : AddChar k ℂ) (hψ : ψ ≠ 1) (hχ : χ ≠ 1) :
    characterOrder ι ψ = characterOrder ι χ :=
  le_antisymm (characterOrder_le_of_nontrivial ι ψ χ hχ) (characterOrder_le_of_nontrivial ι χ ψ hψ)

variable (k) in
/-- The common integral coefficient order defined using all characters, without choosing one. -/
def sharedCharacterOrder : Subalgebra ℤ_[2] Coeff := ⨆ χ : AddChar k ℂ, characterOrder ι χ

theorem sharedCharacterOrder_eq (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    sharedCharacterOrder k ι = characterOrder ι ψ :=
  le_antisymm (iSup_le fun χ ↦ characterOrder_le_of_nontrivial ι χ ψ hψ)
    (le_iSup (fun χ : AddChar k ℂ ↦ characterOrder ι χ) ψ)

private theorem exists_nontrivial_character : ∃ ψ : AddChar k ℂ, ψ ≠ 1 := by
  have : Nontrivial (AddChar k ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  exact exists_ne 1

/-- The single integral ring is finite as a module over the 2-adic integers. -/
instance sharedCharacterOrder_finite : Module.Finite ℤ_[2] (sharedCharacterOrder k ι) := by
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_character (k := k)
  rw [sharedCharacterOrder_eq ι ψ hψ]
  infer_instance

/-- The precision indexed by n is reduction modulo the (n+1)-st power of (2). -/
abbrev binaryOrderLevel (S : Subalgebra ℤ_[2] Coeff) (n : ℕ) :=
  S ⧸ (Ideal.span ({(2:S)} : Set S))^(n+1)

/-- Reduction from precision t+1 to r+1 on an integral coefficient order. -/
abbrev binaryOrderReduce (S : Subalgebra ℤ_[2] Coeff) {r t : ℕ} (h : r ≤ t) :
    binaryOrderLevel S t →+* binaryOrderLevel S r :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

/-- Equality of the original subalgebras gives the canonical equivalence on their quotients. -/
def binaryOrderLevelCongr {S T : Subalgebra ℤ_[2] Coeff} (e : S = T) (n : ℕ) :
    binaryOrderLevel S n ≃+* binaryOrderLevel T n := e ▸ RingEquiv.refl _

theorem binaryOrderLevelCongr_reduce {S T : Subalgebra ℤ_[2] Coeff} (e : S = T)
    {r t : ℕ} (h : r ≤ t) (z : binaryOrderLevel S t) :
    binaryOrderLevelCongr e r (binaryOrderReduce S h z) =
      binaryOrderReduce T h (binaryOrderLevelCongr e t z) := by subst T; rfl

/-- Precision-by-precision identification between any two original nontrivial characters. -/
def characterOrderLevelEquiv (ψ χ : AddChar k ℂ) (hψ : ψ ≠ 1) (hχ : χ ≠ 1) (n : ℕ) :
    characterOrderLevel ι ψ (n+1) ≃+* characterOrderLevel ι χ (n+1) :=
  binaryOrderLevelCongr (characterOrder_eq_of_nontrivial ι ψ χ hψ hχ) n

theorem characterOrderLevelEquiv_reduce (ψ χ : AddChar k ℂ) (hψ : ψ ≠ 1) (hχ : χ ≠ 1)
    {r t : ℕ} (h : r ≤ t) (z : characterOrderLevel ι ψ (t+1)) :
    characterOrderLevelEquiv ι ψ χ hψ hχ r (originalOrderReduce ι ψ h z) =
      originalOrderReduce ι χ h (characterOrderLevelEquiv ι ψ χ hψ hχ t z) :=
  binaryOrderLevelCongr_reduce (characterOrder_eq_of_nontrivial ι ψ χ hψ hχ) h z

/-- Comparison of the character-independent positive precision with the given character. -/
def sharedCharacterOrderLevelEquiv (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (n : ℕ) :
    binaryOrderLevel (sharedCharacterOrder k ι) n ≃+* characterOrderLevel ι ψ (n+1) :=
  binaryOrderLevelCongr (sharedCharacterOrder_eq ι ψ hψ) n

instance sharedCharacterOrderLevel_finite (n : ℕ) :
    Finite (binaryOrderLevel (sharedCharacterOrder k ι) n) := by
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_character (k := k)
  exact Finite.of_injective _ (sharedCharacterOrderLevelEquiv ι ψ hψ n).injective

theorem sharedCharacterOrderLevelEquiv_reduce (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    {r t : ℕ} (h : r ≤ t) (z : binaryOrderLevel (sharedCharacterOrder k ι) t) :
    sharedCharacterOrderLevelEquiv ι ψ hψ r (binaryOrderReduce _ h z) =
      originalOrderReduce ι ψ h (sharedCharacterOrderLevelEquiv ι ψ hψ t z) :=
  binaryOrderLevelCongr_reduce (sharedCharacterOrder_eq ι ψ hψ) h z

end DimensionGrowth.Fourier
