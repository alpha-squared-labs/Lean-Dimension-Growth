/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCommonCoefficientLattices
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierUniversalReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicIntegerRingValuation

/-! The original Fourier characters over the positive binary quotients of
the integer ring of a finite coefficient extension. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (inc : characterCoefficientField ι ψ ≤ E)
local notation "O" => integralClosure ℤ_[2] E
local notation "I" => Ideal.span ({(2:O)} : Set (O))

/-- The embedded character order maps into the full integer ring of the
chosen extension. Every element is integral over the 2-adic integers. -/
def characterOrderToExtensionIntegers : characterOrder ι ψ →+* (O) := by
  let f : characterOrder ι ψ →ₐ[ℤ_[2]] E :=
    { ((IntermediateField.inclusion inc).toRingHom.comp (orderToCharacterField ι ψ)) with
      commutes' := fun _ ↦ rfl }
  exact f.toRingHom.codRestrict (O).toSubring
    (fun x ↦ (Algebra.IsIntegral.isIntegral (R := ℤ_[2]) x).map f)

/-- The quotient of the full integer ring of the extension by `2^(n+1)`. -/
abbrev extensionIntegerLevel (n : ℕ) := (O) ⧸ (I)^(n+1)

instance extensionIntegerLevel_finite [FiniteDimensional ℚ_[2] E] (n : ℕ) :
    Finite (extensionIntegerLevel E n) := by
  unfold extensionIntegerLevel
  rw [Ideal.span_singleton_pow]
  exact finite_padicIntegerRing_quotient_pow (ℓ := 2) (E' := E) (n+1)

/-- The scalar map at positive precision obtained from the integral
embedding of orders. -/
def extensionIntegerLevelMap (n : ℕ) :
    characterOrderLevel ι ψ (n+1) →+* extensionIntegerLevel E n :=
  Ideal.quotientMap ((I)^(n+1)) (characterOrderToExtensionIntegers ι ψ E inc) (by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat])

/-- Reduction from a higher to a lower positive precision in the same
integer ring, allowing ramification of the coefficient extension. -/
abbrev extensionIntegerReduce {s t : ℕ} (st : s ≤ t) :
    extensionIntegerLevel E t →+* extensionIntegerLevel E s :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ st))

theorem extensionIntegerLevelMap_reduce {s t : ℕ} (st : s ≤ t) (x : characterOrderLevel ι ψ (t+1)) :
    extensionIntegerReduce E st (extensionIntegerLevelMap ι ψ E inc t x) =
      extensionIntegerLevelMap ι ψ E inc s (originalOrderReduce ι ψ st x) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The original additive character viewed in `O_E/2^(n+1)`. -/
def extensionIntegerCharacter (n : ℕ) : AddChar k (extensionIntegerLevel E n) :=
  (extensionIntegerLevelMap ι ψ E inc n).toMonoidHom.compAddChar (originalOrderCharacter ι ψ n)

theorem extensionIntegerCharacter_reduce {s t : ℕ} (st : s ≤ t) (a : k) :
    extensionIntegerReduce E st (extensionIntegerCharacter ι ψ E inc t a) =
      extensionIntegerCharacter ι ψ E inc s a := by
  exact (extensionIntegerLevelMap_reduce ι ψ E inc st (originalOrderCharacter ι ψ t a)).trans
    (congrArg (extensionIntegerLevelMap ι ψ E inc s) (originalOrderCharacter_reduce ι ψ st a))

private theorem sumMapOfZero {R S T : Type} [CommRing R] [CommRing S] [Fintype T] (f : R →+* S)
    (u : T → R) (h : ∑ x, u x = 0) : ∑ x, f (u x) = 0 := by
  rw [←map_sum, h, map_zero]

theorem extensionIntegerCharacter_sum (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ) :
    ∑ a : k, extensionIntegerCharacter ι ψ E inc n a = 0 := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  exact sumMapOfZero (extensionIntegerLevelMap ι ψ E inc n) (originalOrderCharacter ι ψ n)
    (originalOrderCharacter_sum (Katz.finiteCharacterResidue ι ψ) odd nt n)

include inc in
theorem extensionIntegerCardUnit (odd : ringChar k ≠ 2) (n : ℕ) : IsUnit (Fintype.card k : extensionIntegerLevel E n) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let φ := extensionIntegerLevelMap ι ψ E inc n
  exact (map_natCast φ (Fintype.card k)) ▸ (originalOrder_cardUnit (Katz.finiteCharacterResidue ι ψ) odd n).map φ

/-- The normalized bounded constructible Fourier transform with extended
integer coefficients is an equivalence at every positive precision. -/
theorem extensionIntegerFourier_isEquivalence [FiniteDimensional ℚ_[2] E] (m : ℕ)
    (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ) :
    (boundedConstructibleVectorTransform k m (extensionIntegerLevel E n)
      (extensionIntegerCharacter ι ψ E inc n) B (fourierOriginLift k) j).IsEquivalence := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  exact boundedConstructibleVectorTransform_isEquivalence k m _ _ B _ j IsCofiltered.nonempty.some
    (extensionIntegerCharacter_sum ι ψ E inc odd nt n) (extensionIntegerCardUnit ι ψ E inc odd n)

end DimensionGrowth.Fourier
