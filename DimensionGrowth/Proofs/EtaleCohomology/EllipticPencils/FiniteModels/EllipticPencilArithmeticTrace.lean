/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticDegreeZero
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactPointAction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilFrobeniusEquivalence
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactTrace
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilOrdinaryDualTransition

/-! The sevenfold reduction on the cohomology of coefficients descended
from the ground field. The Frobenius in the trace identity and the
weight bound is the actual geometric pullback on the arithmetic model. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits WeierstrassCurve
open scoped Classical ENNReal
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
  (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {z : GenericPoint (Alg k)} (root : z ^ Fintype.card k - z =
    algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
local notation "inc" => algebraMap k (Alg k)
local instance : NeZero (2 : Alg k) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat, map_zero] using h))⟩
local instance : NeZero (3 : Alg k) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat, map_zero] using h))⟩

/-- Specialization of the actual families of global dual sheaf morphisms
whose coefficient-reduction squares commute on the geometric open. -/
abbrev pencilOrdinaryDualSheafSections : ModuleCat.{1} Coeff :=
  (ModuleCat.extendScalars (specialize k ι ψ)).obj
    (ordinaryDualSheafSectionModule (inc m) (inc d) (inc e)
      (geometricBaseEvaluation m d e) (geometricBaseEvaluation_over m d e) root)

local notation "V" j => arithmeticCompactGroup m d e ι ψ j
local notation "Fr" j => arithmeticCompactFrobenius m d e ι ψ j
local notation "Z" => kloostermanPunctures (fixedSquareDiscriminant m d e)
local notation "B" => pencilOrdinaryDualSheafSections m d e ι ψ root

/-- Positive-degree inputs of curve cohomology for the fixed geometric
operator. Over algebraically closed constants one may choose coordinates
in the one-dimensional Tate target of the separating pairing. -/
structure ArithmeticCurveComparisons : Prop where
  finiteFirst : Module.Finite Coeff (V 1)
  poincare : ∃ pairing : (V 2) →ₗ[Coeff] (B →ₗ[Coeff] Coeff), Function.Injective pairing
  gos : (Module.finrank Coeff (V 1) : ℝ≥0∞) + 4 =
      Module.finrank Coeff (V 0) + (Module.finrank Coeff (V 2) : ℝ≥0∞) +
        2 * ((Z).card : ℝ≥0∞) + pencilTotalSwan m d e ι ψ root
  trace : letI := Fintype.ofFinite (fieldPoints m d e k)
      (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
        ι (LinearMap.trace Coeff _ (Fr 0)) - ι (LinearMap.trace Coeff _ (Fr 1)) +
        ι (LinearMap.trace Coeff _ (Fr 2))
  weight : ∀ μ, (Fr 1).HasEigenvalue μ → ‖ι μ‖ ≤ residueSize k

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

theorem ellipticFourier_of_arithmeticComparisons (large : 3 < p) (nt : ψ ≠ 1)
    (c : ArithmeticCurveComparisons m d e ι ψ root) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ 16 * residueSize k := by
  obtain ⟨fin,⟨pair,inj⟩,gos,trace,weight⟩ := c
  have : Subsingleton (V 0) := ModuleCat.isZero_iff_subsingleton.mp (arithmeticCompactGroup_zero m d e ι ψ)
  have : Subsingleton B := ModuleCat.isZero_iff_subsingleton.mp
    (ordinaryDualSheafSectionModule_specialize_zero (inc m) (inc d) (inc e) (geometricBaseEvaluation m d e)
      (geometricBaseEvaluation_over m d e) root ι ψ large nt)
  have : Subsingleton (V 2) := inj.subsingleton
  let := Fintype.ofFinite (fieldPoints m d e k)
  exact ellipticFourier_of_trace_rank m d e ι ψ large (arithmeticCompactGroup m d e ι ψ) (fun j ↦ Fr j.val)
    (pencilFirst_rank_of_gos m d e ι ψ root large nt (arithmeticCompactGroup m d e ι ψ) gos)
    ((Finset.sum_congr rfl (fun x _ ↦ (rationalDeckTrace_eq m d e ι ψ x).symm)).trans trace) weight

/-- Uniform hypotheses for the geometric Frobenius of the arithmetic
model at the original additive character over each residue field. -/
def UniformArithmeticCurveComparisons : Prop :=
  ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    max 3 p₀ < ringChar k → ∀ (m d e : k) (ψ : AddChar k ℂ), ψ ≠ 1 →
    ∃ (ι : Coeff →+* ℂ) (z : GenericPoint (Alg k))
      (r : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X),
      ArithmeticCurveComparisons m d e ι ψ r

theorem uniformTrace_of_arithmeticComparisons (h : UniformArithmeticCurveComparisons) : FixedSquareEllipticTraceBound := by
  obtain ⟨p₀,c⟩ := h
  refine ⟨p₀,16,?_⟩
  intro k _ _ large m d e ψ nt
  have hp : 3 < ringChar k := (le_max_left 3 p₀).trans_lt large
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun eq ↦ hp.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa only [Nat.cast_ofNat] using eq)))⟩
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let := ZMod.algebra k (ringChar k)
  obtain ⟨ι,z,r,cmp⟩ := c k large m d e ψ nt
  exact ellipticFourier_of_arithmeticComparisons m d e ι ψ r hp nt cmp

end DimensionGrowth.FixedSquareEllipticOpen
