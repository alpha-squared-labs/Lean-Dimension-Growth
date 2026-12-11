/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyPartialBlocks
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Widths of the complete binary system in the nine-coordinate quotient.
The occurrence of the square of the second light variable is forced by
the equality of the spaces of partial derivatives. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- All binary quadrics occur in the span of the three heavy partials.
In particular a heavy partial contains the square of the second coordinate. -/
theorem nineBinaryHeavyPartials_squareWeight {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (weights : normalWeights G w) (binary : nineBinaryHeavyPartials G (Tuple.sort w)) :
    2*w (Tuple.sort w 1)+w (Tuple.sort w 6)≤1 := by
  classical
  let σ := Tuple.sort w
  let a := quadraticMonomialIndex (σ 1) (σ 1)
  let P (i : Fin 3) := pderiv (σ (Fin.natAdd 6 i)) G
  have hit : ∃ i, (P i).coeff a ≠ 0 := by
    by_contra! absent
    let L := lcoeff k a
    have incl : Submodule.span k (Set.range P) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact absent i
    change Submodule.span k (Set.range P) = _ at binary
    rw [binary] at incl
    have h := incl (Submodule.subset_span (Set.mem_range_self (f:=binaryQuadraticBasis k (σ 0) (σ 1)) 2))
    change (monomial a (1:k)).coeff a=0 at h
    simp at h
  obtain ⟨i,hi⟩ := hit
  change (pderiv (σ (Fin.natAdd 6 i)) G).coeff a ≠ 0 at hi
  rw [coeff_pderiv] at hi
  have cost := weights.2 _ (mem_support_iff.mpr (left_ne_zero_of_mul hi))
  have single (j : Fin 9) : (∑ l, ((Finsupp.single j 1 : Fin 9 →₀ ℕ) l : ℝ)*w l)=w j := by
    simp [Finsupp.single_apply]
  simp only [a,quadraticMonomialIndex,Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,single] at cost
  have order : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have lower := order (show (6:Fin 9)≤Fin.natAdd 6 i by change 6≤6+i.val; omega)
  change w (σ 6)≤w (σ (Fin.natAdd 6 i)) at lower
  change 2*w (σ 1)+w (σ 6)≤1
  linarith

/-- Both binary coordinates have weight below `1/38`. The sum of the four
middle weights is at most two, which bounds the product of their widths. -/
theorem nineBinaryHeavyPartials_lightMiddle {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) (weights : normalWeights G w)
    (binary : nineBinaryHeavyPartials G (Tuple.sort w))
    (first : w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1) (large : 18/19<w (Tuple.sort w 6)) :
    let u := w ∘ Tuple.sort w
    (∀ i : Fin 2, u (i.castAdd 7)<1/38) ∧ u 2+u 3+u 4+u 5≤2 := by
  let u := w ∘ Tuple.sort w
  have order : Monotone u := Tuple.monotone_sort w
  have square := nineBinaryHeavyPartials_squareWeight weights binary
  have pair := nineVariable_binaryPartialWeights hom rank weights
  have zero : 0≤u 0 := (weights.1 _).1
  have mid := order (show (3:Fin 9)≤4 by decide)
  change u 0+2*u 4≤1 at first
  change 18/19<u 6 at large
  change 2*u 1+u 6≤1 at square
  change u 0+u 2+u 5≤1 at pair
  constructor
  · intro i
    have le := order (show i.castAdd 7≤(1:Fin 9) by change i.val≤1; omega)
    change u (i.castAdd 7)<1/38
    linarith only [le,square,large]
  · change u 2+u 3+u 4+u 5≤2
    linarith only [first,pair,mid,zero]

end DimensionGrowth
