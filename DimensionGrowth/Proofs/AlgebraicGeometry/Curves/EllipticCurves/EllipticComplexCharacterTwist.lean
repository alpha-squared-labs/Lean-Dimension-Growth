/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialLocal
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFiniteCharacterTwist
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
import TauCeti.Topology.Bases
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The complex additive character in the elliptic pencil and its unique
lift to the 2-adic coefficients. The same lift is used for finite-field
Frobenius, the linear twist at infinity and the actual elliptic Tate module. -/

@[expose] public noncomputable section
open scoped Classical WithZero
namespace DimensionGrowth.EllipticArtinSchreier

open ArtinSchreierInfinity KloostermanPolynomialCover

variable {k : Type} [Field k] [Fintype k]

open Cardinal in
/-- A coefficient embedding can always be chosen: the two algebraically
closed fields have characteristic zero and the cardinality of the continuum. -/
theorem twoAdicComplexEquiv_exists : Nonempty (Coeff ≃+* ℂ) := by
  have : TopologicalSpace.SeparableSpace ℚ_[2] :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (Padic.denseRange_ratCast 2)
  have padic : #ℚ_[2] = 𝔠 := le_antisymm
    (TauCeti.mk_le_continuum_of_secondCountableTopology _) (continuum_le_cardinal_of_nontriviallyNormedField _)
  have card : #Coeff = 𝔠 := by
    refine le_antisymm ?_ (continuum_le_cardinal_of_module ℚ_[2] Coeff)
    simpa only [lift_id, padic, max_eq_left aleph0_le_continuum] using
      Algebra.IsAlgebraic.lift_cardinalMk_le_max ℚ_[2] Coeff
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (card ▸ aleph0_lt_continuum)
    (Cardinal.eq.mp (card.trans mk_complex.symm))

/-- The unique lift of the specified finite-field character through ι. -/
def twoAdicLift (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : AddChar k Coeff :=
  (ArtinSchreierTwist.existsUnique_character_lift ι ψ).choose

theorem twoAdicLift_apply (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (a : k) :
    ι (twoAdicLift ι ψ a) = ψ a :=
  (ArtinSchreierTwist.existsUnique_character_lift ι ψ).choose_spec.1 a

theorem twoAdicLift_ne_one (ι : Coeff →+* ℂ) {ψ : AddChar k ℂ} (nt : ψ ≠ 1) :
    twoAdicLift ι ψ ≠ 1 := by
  intro trivial
  apply nt
  exact DFunLike.ext _ _ fun a ↦ by simpa [trivial] using (twoAdicLift_apply ι ψ a).symm

/-- At every finite extension, and for every point on the torsor over r,
the actual 2-adic rank-one Frobenius value recovers the original complex
trace character. It is pure of weight zero with this embedding. -/
theorem twoAdicLift_frobenius {E Ω : Type*} [Field E] [Fintype E] [Algebra k E]
    [Field Ω] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] [Algebra.IsAlgebraic E Ω]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {r : E} {z : Ω}
    (root : z ^ Fintype.card k - z = algebraMap E Ω r) :
    let α : Coeff := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
      (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω)⁻¹
    ι α = ψ (Algebra.trace k E r) ∧ TauCeti.IsIotaPure ι (Fintype.card E) 0 α := by
  refine ⟨ArtinSchreierTwist.geometricFrobenius_value_lift ι ψ _ (twoAdicLift_apply ι ψ) root, ?_⟩
  apply TauCeti.isIotaPure_zero_of_pow_eq_one (ι := ι) (n := Fintype.card k) Fintype.card_ne_zero
  rw [ArtinSchreierTwist.geometricFrobenius_value, ← AddChar.map_nsmul_eq_pow,
    card_nsmul_eq_zero, AddChar.map_zero_eq_one]

variable {K : Type} [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The actual covariant Tate module and its contragredient, twisted by
the same character that recovers the original complex trace at closed
points, have zero geometric coinvariants. -/
theorem twoAdicLift_tateCoinvariants (large : 3 < p) (W : WeierstrassCurve (RatFunc K))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X) :
    let ρ := extendIntegral (curveTateAction W)
    let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
    Subsingleton (coefficientTwist ρ χ).Coinvariants ∧
      Subsingleton (coefficientTwist ρ.dual χ).Coinvariants :=
  finiteCharacter_coinvariants large W _ (twoAdicLift_ne_one ι nt) z root

/-- On the cyclic quotient of that same generic character, the only
upper break at infinity is one and its Swan conductor is one. -/
theorem twoAdicLift_linearSwan (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X) :
    ∃ (L : IntermediateField (RatFunc K) (GenericPoint K)) (normal : Normal (RatFunc K) L)
      (χ : Gal(L/(RatFunc K)) →* Coeffˣ), χ ≠ 1 ∧ Function.Surjective (restriction L normal) ∧
        ArtinSchreierTwist.character (twoAdicLift ι ψ) root = χ.comp (restriction L normal) ∧
        Module.finrank (RatFunc K) L = p ∧
        ∃ w : Valuation L ℤᵐ⁰, Function.Surjective w ∧
          (w.comap (algebraMap (RatFunc K) L)).IsEquiv (infinity K) ∧ restrictionIndex (RatFunc K) w = p ∧
          (∀ u : ℝ, upperGroup (RatFunc K) w u = if u ≤ 1 then ⊤ else ⊥) ∧
          ∀ N ≥ 1, wildConductorSum (RatFunc K) w N χ = 1 := by
  have hx : value (Polynomial.X : Polynomial K) = RatFunc.X := RatFunc.algebraMap_X
  have equ : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) (value Polynomial.X) :=
    hx ▸ root
  simpa only [Polynomial.natDegree_X, Nat.cast_one, hx] using
    (polynomial_character_pole (p := p) (twoAdicLift ι ψ) (twoAdicLift_ne_one ι nt)
      (Polynomial.X : Polynomial K) (by simp) (by simp) equ)

end DimensionGrowth.EllipticArtinSchreier
