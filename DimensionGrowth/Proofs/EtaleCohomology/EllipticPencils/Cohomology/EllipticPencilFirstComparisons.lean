/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilSecondVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticTrace

/-! The remaining curve comparisons for the original Fourier coefficient
use only the arithmetic first compact group and its geometric Frobenius. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits WeierstrassCurve
open scoped Classical ENNReal
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
variable {k : Type} [Field k] [Fintype k] [NeZero (2 : k)] [NeZero (3 : k)]
  (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {z : GenericPoint (Alg k)} (root : z ^ Fintype.card k - z =
    algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
local notation "V" n:arg => arithmeticCompactGroup m d e ι ψ n
local notation "Fr" n:arg => arithmeticCompactFrobenius m d e ι ψ n

/-- The Euler characteristic and trace identities after eliminating both
outside degrees, still for the prescribed character of the original field. -/
structure ArithmeticFirstComparisons : Prop where
  finiteFirst : Module.Finite Coeff (V 1)
  gos : (Module.finrank Coeff (V 1) : ℝ≥0∞) + 4 =
    2 * ((kloostermanPunctures (fixedSquareDiscriminant m d e)).card : ℝ≥0∞) +
      pencilTotalSwan m d e ι ψ root
  trace : letI := Fintype.ofFinite (fieldPoints m d e k)
    (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) = -ι (LinearMap.trace Coeff _ (Fr 1))
  weight : ∀ μ, (Fr 1).HasEigenvalue μ → ‖ι μ‖ ≤ residueSize k

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

theorem arithmeticComparisons_iff_firstDegree (large : 3 < p) (nt : ψ ≠ 1) :
    ArithmeticCurveComparisons m d e ι ψ root ↔ ArithmeticFirstComparisons m d e ι ψ root := by
  have h₀ : Subsingleton (V 0) := ModuleCat.isZero_iff_subsingleton.mp (arithmeticCompactGroup_zero m d e ι ψ)
  have h₂ : Subsingleton (V 2) := ModuleCat.isZero_iff_subsingleton.mp (arithmeticCompactSecond_zero m d e ι ψ large nt)
  have tr₀ : LinearMap.trace Coeff _ (Fr 0) = 0 := by
    rw [show Fr 0 = 0 from LinearMap.ext fun _ ↦ h₀.elim _ _,map_zero]
  have tr₂ : LinearMap.trace Coeff _ (Fr 2) = 0 := by
    rw [show Fr 2 = 0 from LinearMap.ext fun _ ↦ h₂.elim _ _,map_zero]
  constructor
  · rintro ⟨fin,_,gos,trace,wt⟩
    refine ⟨fin,?_,?_,wt⟩
    · simpa only [Module.finrank_eq_zero_of_subsingleton Coeff (V 0),
        Module.finrank_eq_zero_of_subsingleton Coeff (V 2),Nat.cast_zero,zero_add] using gos
    · simpa only [tr₀,tr₂,map_zero,zero_sub,add_zero] using trace
  · rintro ⟨fin,gos,trace,wt⟩
    refine ⟨fin,⟨0,fun _ _ _ ↦ h₂.elim _ _⟩,?_,?_,wt⟩
    · simpa only [Module.finrank_eq_zero_of_subsingleton Coeff (V 0),
        Module.finrank_eq_zero_of_subsingleton Coeff (V 2),Nat.cast_zero,zero_add] using gos
    · simpa only [tr₀,tr₂,map_zero,zero_sub,add_zero] using trace

/-- The individual bound with constant 16 follows from the remaining
degree-one inputs, without a duality or a top-degree hypothesis. -/
theorem ellipticFourier_of_firstComparisons (large : 3 < p) (nt : ψ ≠ 1)
    (cmp : ArithmeticFirstComparisons m d e ι ψ root) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ 16 * residueSize k :=
  ellipticFourier_of_arithmeticComparisons m d e ι ψ root large nt
    ((arithmeticComparisons_iff_firstDegree m d e ι ψ root large nt).mpr cmp)

/-- The remaining comparisons are all on the same first cohomology group,
for the original character and one coefficient embedding at each parameter. -/
def UniformArithmeticFirstComparisons : Prop :=
  ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    max 3 p₀ < ringChar k → ∀ (m d e : k) (ψ : AddChar k ℂ), ψ ≠ 1 →
    ∃ (ι : Coeff →+* ℂ) (z : GenericPoint (Alg k))
      (r : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X),
      ArithmeticFirstComparisons m d e ι ψ r

theorem uniformTrace_of_firstComparisons (h : UniformArithmeticFirstComparisons) :
    FixedSquareEllipticTraceBound := by
  apply uniformTrace_of_arithmeticComparisons
  obtain ⟨p₀,cmp⟩ := h
  refine ⟨p₀,fun k _ _ _ _ large m d e ψ nt ↦ ?_⟩
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let := ZMod.algebra k (ringChar k)
  obtain ⟨ι,z,r,first⟩ := cmp k large m d e ψ nt
  exact ⟨ι,z,r,(arithmeticComparisons_iff_firstDegree m d e ι ψ r
    ((le_max_left 3 p₀).trans_lt large) nt).mpr first⟩

end DimensionGrowth.FixedSquareEllipticOpen
