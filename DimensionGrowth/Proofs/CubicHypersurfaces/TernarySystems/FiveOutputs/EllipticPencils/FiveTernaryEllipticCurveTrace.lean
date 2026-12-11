/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticDiscriminant
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFiniteCharacterTwist

/-! Compact-support calculation for the elliptic pencil, with the
geometric comparison hypotheses on one curve system. The geometric generic
representation in duality is the dual of the actual elliptic Tate module,
twisted by the character of the given finite field. -/

@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k]

def fixedSquareGenericCurve (m d e : k) : WeierstrassCurve (RatFunc (Alg k)) :=
  let φ := (RatFunc.C (K:=Alg k)).comp (algebraMap k (Alg k))
  (fixedSquareDoubleCover (φ m) (φ d) (φ e) RatFunc.X).curve

/-- A uniform numerical conclusion from the trace, duality, tame ramification,
GOS and weight comparisons. The degree-eight discriminant gives at most nine
geometric punctures. The nontrivial AS twist kills the actual generic
coinvariants, including for non-prime ground fields. -/
theorem fiveTernary_ellipticCurveTrace {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    [NeZero (2:k)] [NeZero (3:k)] (large : 3 < p) (m d e : k)
    (ψ : AddChar k Coeff) (nt : ψ ≠ 1) (ι : Coeff →+* ℂ) (z : GenericPoint (Alg k))
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
    (H : EtaleData) (L : H.curveSystem k (kloostermanPunctures (fixedSquareDiscriminant m d e)))
    (rank : H.curveRank L = 2) (h₀ : H.curveCompactRank L 0 = 0)
    (duality : H.curveCompactRank L 2 = Module.finrank Coeff
      (coefficientTwist (extendIntegral (curveTateAction (fixedSquareGenericCurve m d e))).dual
        (ArtinSchreierTwist.character ψ root)).Coinvariants)
    (gos : (H.curveCompactRank L 0:ℤ) - H.curveCompactRank L 1 + H.curveCompactRank L 2 =
      (H.curveRank L:ℤ) * (2 - (kloostermanPunctures (fixedSquareDiscriminant m d e)).card) -
        ∑ x, (H.swan L x:ℤ))
    (tame : ∀ x, x.val ≠ kloostermanInfinity (Alg k) → H.swan L x = 0)
    (wild : ∀ x, x.val = kloostermanInfinity (Alg k) → H.swan L x ≤ 2)
    (α : Fin 3 → Multiset ℂ) (ranks : ∀ i, (α i).card = H.curveCompactRank L i.val)
    (trace : (∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
        ι (ψ t)*((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ)) =
      (α 0).sum - (α 1).sum + (α 2).sum)
    (weight : ∀ v ∈ α 1, ‖v‖ ≤ residueSize k) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ι (ψ t)*((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ)‖ ≤ 16*residueSize k := by
  have := (finiteCharacter_coinvariants large (fixedSquareGenericCurve m d e) ψ nt z root).2
  have h₂ : H.curveCompactRank L 2 = 0 := duality.trans (Module.finrank_eq_zero_of_subsingleton ..)
  let Z := kloostermanPunctures (fixedSquareDiscriminant m d e)
  let infinityPoint : Z := ⟨kloostermanInfinity _, Finset.mem_insert_self ..⟩
  have onlyInfinity : (∑ x : Z, (H.swan L x:ℤ)) = H.swan L infinityPoint := by
    apply Finset.sum_eq_single_of_mem infinityPoint (Finset.mem_univ _)
    intro x _ ne
    rw [tame x (fun eq ↦ ne (Subtype.ext eq)), Nat.cast_zero]
  have conductor := wild infinityPoint rfl
  have punctures := fixedSquareEllipticPunctures_card m d e
  rw [rank,h₀,h₂,onlyInfinity] at gos
  have cap : (α 1).card ≤ 16 := by
    rw [ranks]
    change H.curveCompactRank L 1 ≤ 16
    omega
  have e₀ : α 0 = 0 := Multiset.card_eq_zero.mp ((ranks 0).trans h₀)
  have e₂ : α 2 = 0 := Multiset.card_eq_zero.mp ((ranks 2).trans h₂)
  rw [trace,e₀,e₂,Multiset.sum_zero,zero_sub,add_zero,norm_neg]
  apply (norm_multiset_sum_le _).trans
  have h := Multiset.sum_le_card_nsmul ((α 1).map norm) (residueSize k) fun y hy ↦ by
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hy
    exact weight v hv
  rw [Multiset.card_map,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (Nat.cast_nonneg _))

end DimensionGrowth
