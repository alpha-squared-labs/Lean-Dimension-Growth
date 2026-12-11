/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierSharedCharacterOrder
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierSharedCharacterOrder
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTraceDescent
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPrimeQuotientCover

/-! A fixed residual characteristic has a single original integral character
order over all finite fields. The chosen trace scalar transports the actual
character at every positive binary precision. -/
public noncomputable section
open CategoryTheory
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] (ι : Coeff →+* ℂ)

/-- The integral order uses only the image of the character even when
the fields of its two presentations have different degrees. -/
theorem characterOrder_le_of_range (ψ : AddChar k ℂ) (θ : AddChar L ℂ)
    (incl : ∀ a, ∃ b, ψ a = θ b) : characterOrder ι ψ ≤ characterOrder ι θ := by
  rintro z ⟨y,rfl⟩
  let f := MonoidAlgebra.lift ℤ_[2] Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom
  change f y ∈ characterOrder ι θ
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨b,h⟩ := incl g.toAdd
    have eq : twoAdicLift ι ψ g.toAdd = twoAdicLift ι θ b := by
      apply ι.injective
      simpa only [twoAdicLift_apply] using h
    rw [MonoidAlgebra.lift_of]
    change twoAdicLift ι ψ g.toAdd ∈ characterOrder ι θ
    rw [eq]
    exact ⟨universal L ℤ_[2] b,specialize_universal L ι θ b⟩
  | add a b ha hb => rw [map_add]; exact (characterOrder ι θ).add_mem ha hb
  | smul r a ha => rw [map_smul]; exact (characterOrder ι θ).smul_mem ha r

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
local notation "θₚ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

theorem characterOrder_eq_primeOrder (ψ : AddChar k ℂ) (nt : ψ≠1) :
    characterOrder ι ψ = characterOrder ι (θₚ) := by
  obtain ⟨h,nh,factor⟩ := ArtinSchreierInfinity.exists_trace_parameter (p:=p) ψ nt
  apply le_antisymm
  · exact characterOrder_le_of_range ι ψ (θₚ) fun a ↦ ⟨_,factor a⟩
  · apply characterOrder_le_of_range ι (θₚ) ψ
    intro b
    obtain ⟨a,ha⟩ := traceDeckHom_surjective k p h nh b
    exact ⟨a,(factor a).symm ▸ congrArg (θₚ) ha.symm⟩

private theorem levelCongr_mk {S T : Subalgebra ℤ_[2] Coeff} (eq : S=T) (n : ℕ)
    (x : S) (y : T) (h : (x:Coeff) = (y:Coeff)) :
    binaryOrderLevelCongr eq n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y := by
  subst T
  obtain rfl : x = y := Subtype.ext h
  rfl

/-- One trace parameter works for every quotient and the identifications commute
with every transition, with no condition on the extension degree of k. -/
theorem originalOrder_primeTrace (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ∃ h : k, h ≠ 0 ∧ ∀ n a,
      binaryOrderLevelCongr (characterOrder_eq_primeOrder (p:=p) ι ψ nt) n (originalOrderCharacter ι ψ n a) =
        originalOrderCharacter ι (θₚ) n (Algebra.trace (ZMod p) k (h*a)) := by
  obtain ⟨h,nh,factor⟩ := ArtinSchreierInfinity.exists_trace_parameter (p:=p) ψ nt
  refine ⟨h,nh,fun n a ↦ ?_⟩
  change binaryOrderLevelCongr _ _ (orderLevelMap ι ψ _ (universal k _ a)) =
    orderLevelMap ι (θₚ) _ (universal (ZMod p) _ _)
  rw [orderLevelMap_universal,orderLevelMap_universal]
  apply levelCongr_mk
  change specialize k ι ψ (universal k ℤ_[2] a) = specialize (ZMod p) ι (θₚ) (universal (ZMod p) ℤ_[2] _)
  rw [specialize_universal,specialize_universal]
  apply ι.injective
  simpa only [twoAdicLift_apply] using factor a

end DimensionGrowth.Fourier
