/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.MonomialDegreeSums

/-! The finite-place factor in the global upper bound, at a centre
where the equation has nonzero constant term. -/

public noncomputable section
open NumberField MvPolynomial Matrix
open scoped BigOperators Classical
namespace DimensionGrowth

private theorem map_evalMatrix {R S : Type} [CommRing R] [CommRing S] {n m : ℕ}
    (φ : R →+* S) (x : Fin m → Vec R n) (t : ℕ) :
    (affineEvaluationMatrix x t).map φ = affineEvaluationMatrix (fun i ↦ φ ∘ x i) t := by
  ext i j
  change φ (eval (x i) (monomial j.val 1)) = eval (φ ∘ x i) (monomial j.val 1)
  rw [map_eval,map_monomial,map_one]

/-- One original complementary determinant controls the minor ideal after
including exactly the content of g. Its column degree sum is prescribed.
The tuple x can be in any integral box, over any fixed number field. -/
theorem affineEvaluation_normIdentity {K : Type} [Field K] [NumberField K] {n m : ℕ} (h e : ℕ)
    (dim : m+Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+e)))
    (g : Poly (Integers K) n) (deg : g.totalDegree ≤ e) (ng : g ≠ 0)
    (x : Fin m → Vec (Integers K) n) (on : ∀ i, eval (x i) g = 0)
    (nz : monomialIdeal x (h+e) ≠ ⊥) :
    ∃ c : Fin m → AffineTerms n (h+e),
      (∑ i, (c i).val.degree) + n*(h+n).choose (n+1) = n*(h+e+n).choose (n+1) ∧
      let s := Fintype.card (AffineTerms n h)
      let d := rowMinor (affineEvaluationMatrix x (h+e)) c
      (Ideal.span {g.coeff 0}).absNorm^s * (monomialIdeal x (h+e)).absNorm =
        (Ideal.span {d}).absNorm * (affineCoefficientIdeal g).absNorm^s := by
  let φ := algebraMap (Integers K) K
  let g' := MvPolynomial.map φ g
  let x' (i) := φ ∘ x i
  let X := affineEvaluationMatrix x (h+e)
  let A := filteredMultiplication g h e
  have ng' : g' ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective φ RingOfIntegers.coe_injective)).mpr ng
  have d' : g'.totalDegree ≤ e := (Finset.sup_mono (support_map_subset φ g)).trans deg
  have indie := filteredMultiplication_independent d' ng' h
  have orth (i) : eval (x' i) g' = 0 := by rw [← map_eval,on,map_zero]
  have full : ∃ c, rowMinor X c ≠ 0 := by
    by_contra! all
    apply nz
    rw [affineEvaluation_minorIdeal]
    exact eq_bot_iff.mpr (Ideal.span_le.mpr (by rintro _ ⟨c,rfl⟩; exact Ideal.mem_bot.mpr (all c)))
  obtain ⟨b,nb⟩ := full
  have mapped : rowMinor (affineEvaluationMatrix x' (h+e)) b ≠ 0 := by
    rw [← map_evalMatrix,rowMinor_map]
    exact (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr nb
  have kernel := affineEvaluation_kernel x' g' d' ng' orth dim ⟨b,mapped⟩
  obtain ⟨split,small,degrees⟩ := affineTerms_complement n h e m dim
  have ideals := complementaryMinor_ideals φ RingOfIntegers.coe_injective X A split
    (by simpa only [X,A,map_evalMatrix,map_filteredMultiplication] using kernel.ge)
    (by simpa only [A,map_filteredMultiplication] using indie)
  have low : rowMinor A (split ∘ Sum.inr) = g.coeff 0 ^ Fintype.card (AffineTerms n h) :=
    filteredMultiplication_constantMinor g _ small
  rw [low,← Ideal.span_singleton_pow,show rowMinorIdeal X = monomialIdeal x (h+e) from
    (affineEvaluation_minorIdeal ..).symm,show rowMinorIdeal A = _ from filteredMultiplication_minorContent g h e ng deg] at ideals
  exact ⟨split ∘ Sum.inl,degrees,by simpa only [map_mul,map_pow] using congrArg Ideal.absNorm ideals⟩

end DimensionGrowth
