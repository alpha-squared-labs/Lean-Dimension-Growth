/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralTrace
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterDetection

/-! An exact finite-level test for the trace formula at all nontrivial
characters. The trivial character component is allowed to be arbitrary. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients WeierstrassCurve
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)

/-- The sum of point and cohomology traces at precision n. -/
def finiteTraceDiscrepancy (n : ℕ) : Level k n :=
  (∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
    universal k (ZMod (2^n)) t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : Level k n)) +
    arithmeticFirstLevelTrace m d e n

/-- Coefficient at the original parameter. A singular fibre contributes zero. -/
theorem finiteTraceDiscrepancy_coeff (n : ℕ) (a : k) :
    (finiteTraceDiscrepancy m d e n).coeff (.ofAdd a) =
      (if (fixedSquareDoubleCover m d e a).curve.IsElliptic then
        ((fixedSquareDoubleCover m d e a).curve.frobeniusTrace : ZMod (2^n)) else 0) +
      (arithmeticFirstLevelTrace m d e n).coeff (.ofAdd a) := by
  have term (t : k) (x : ℤ) : universal k (ZMod (2^n)) t * (x : Level k n) =
      MonoidAlgebra.single (.ofAdd t) (x : ZMod (2^n)) := by
    change MonoidAlgebra.single (.ofAdd t) (1:ZMod (2^n)) * (x : Level k n) = _
    rw [mul_comm, ← zsmul_eq_mul, MonoidAlgebra.smul_single, zsmul_eq_mul,mul_one]
  simp only [finiteTraceDiscrepancy,term,MonoidAlgebra.coeff_add,Finsupp.add_apply,
    MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,
    EmbeddingLike.apply_eq_iff_eq]
  simp

theorem finiteTraceDiscrepancy_reduce (n : ℕ) :
    finiteTraceDiscrepancy m d e n = modPow k n
      (integralEllipticPointSum m d e + arithmeticCompactFirst_integralTrace m d e) := by
  simp only [finiteTraceDiscrepancy,integralEllipticPointSum,arithmeticCompactFirst_reduceTrace,
    map_add,map_sum,map_mul,map_intCast, modPow,change_universal]

/-- The global trace formula for every nontrivial character is equivalent
to constancy of all coefficients of the finite discrepancies at every precision.
This accommodates fields of arbitrary degree over their prime field. -/
theorem nontrivialTrace_iff_finiteCoefficients (ι : Coeff →+* ℂ) :
    (∀ ψ : AddChar k ℂ, ψ ≠ 1 →
      letI := Fintype.ofFinite (fieldPoints m d e k)
      (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
        -ι (LinearMap.trace Coeff _ (arithmeticCompactFrobenius m d e ι ψ 1))) ↔
      ∀ (n : ℕ) (a : k), (finiteTraceDiscrepancy m d e n).coeff (.ofAdd a) =
        (finiteTraceDiscrepancy m d e n).coeff 1 := by
  let := Fintype.ofFinite (fieldPoints m d e k)
  let z := integralEllipticPointSum m d e + arithmeticCompactFirst_integralTrace m d e
  have zero (ψ : AddChar k ℂ) :
      (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
      -ι (LinearMap.trace Coeff _ (arithmeticCompactFrobenius m d e ι ψ 1)) ↔
      specialize k ι ψ z = 0 := by
    rw [← integralEllipticPointSum_specialize,arithmeticCompactFirst_specializeTrace,← map_neg,
      ι.injective.eq_iff,← add_eq_zero_iff_eq_neg]
    simp only [z,map_add]
  simp_rw [zero]
  rw [specialize_nontrivial_zero_iff]
  have coeff (n : ℕ) (a : Multiplicative k) :
      (finiteTraceDiscrepancy m d e n).coeff a = PadicInt.toZModPow n (z.coeff a) := by
    rw [finiteTraceDiscrepancy_reduce]
    exact MonoidAlgebra.coeff_mapRingHom _ _ _
  simp_rw [coeff]
  exact ⟨fun eq n a ↦ congrArg (PadicInt.toZModPow n) (eq a),
    fun eq a ↦ PadicInt.ext_of_toZModPow.mp (fun n ↦ eq n a)⟩

end DimensionGrowth.FixedSquareEllipticOpen
