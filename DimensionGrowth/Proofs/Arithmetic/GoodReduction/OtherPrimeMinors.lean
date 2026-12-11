/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeDeficits
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! The local factor used in the prime-to-p valuation sum in the strong coefficient-height cutoff.
The residue field and all distinguished partial derivatives can vary.
The conic branch uses projection from a rational point. Higher degrees use
the leading-one finite-field estimate. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {R : Type} [CommRing R] {k : Type} [Field k] [Fintype k]

private theorem goodPrime_classes {n m : ℕ} (red : R →+* k) (g : Poly R (n+1))
    (x : Fin m → Vec R (n+1)) (on : ∀ i, eval (x i) g = 0) (u : Finset (Fin m))
    (regular : ∀ i, i ∉ u → ∃ j, red (eval (x i) (pderiv j g)) ≠ 0)
    {A : ℝ} (count : CardBound {y : Vec k (n+1) | eval y (MvPolynomial.map red g) = 0} A) :
    ∃ S : Finset (Vec k (n+1)), (S.card:ℝ) ≤ A ∧ (∀ i, i ∉ u → red ∘ x i ∈ S) ∧
      ∀ y ∈ S, ∃ j, eval y (pderiv j (MvPolynomial.map red g)) ≠ 0 := by
  classical
  let G := MvPolynomial.map red g
  let S := Finset.univ.filter (fun y : Vec k (n+1) ↦ eval y G = 0 ∧ ∃ j, eval y (pderiv j G) ≠ 0)
  have incl : (S : Set (Vec k (n+1))) ⊆ {y | eval y G = 0} := fun _ h ↦ (Finset.mem_filter.mp h).2.1
  have card := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard incl count.1)
  refine ⟨S,by simpa only [Set.ncard_coe_finset] using card.trans count.2,?_,
    fun _ h ↦ (Finset.mem_filter.mp h).2.2⟩
  intro i hi
  obtain ⟨j,good⟩ := regular i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,j,?_⟩
  · simp only [G,← map_eval,on,map_zero]
  · simpa only [G,pderiv_map,← map_eval] using good

/-- A count for this residue equation alone controls the valuation of every
maximal minor. The distinguished smooth coordinate may vary with the row. -/
theorem otherPrime_curveMinor_of_pointBound [IsDedekindDomain R] (red : R →+* k)
    (sur : Function.Surjective red) (nz : RingHom.ker red ≠ ⊥) (g : Poly R 2)
    {A : ℝ} (pos : 0 < A) (count : CardBound {y : Vec k 2 | eval y (MvPolynomial.map red g) = 0} A)
    (t m : ℕ) (x : Fin m → Vec R 2) (on : ∀ i, eval (x i) g = 0) (u : Finset (Fin m))
    (reg : ∀ i, i ∉ u → ∃ j, red (eval (x i) (pderiv j g)) ≠ 0) :
    let s := (m:ℝ)/A
    monomialIdeal x t ≤ (RingHom.ker red)^⌊m*s/2-u.card*s-2*m⌋₊ := by
  intro s
  obtain ⟨S,cap,cover,smooth⟩ := goodPrime_classes (n := 1) red g x on u reg count
  have bound := smoothResidues_minorIdeal red sur nz g x on S u cover smooth t ⌊s⌋₊
  simp only [curveJet_count] at bound
  exact bound.trans (Ideal.pow_le_pow_right (curveResidue_deficit m u.card S.card pos cap))

/-- For every geometrically irreducible plane conic the unconditioned
good-prime minor estimate uses the explicit denominator `q+2`. -/
theorem otherPrime_conicMinor [IsDedekindDomain R] (red : R →+* k) (sur : Function.Surjective red)
    (nz : RingHom.ker red ≠ ⊥) (g : Poly R 2) (deg : (MvPolynomial.map red g).totalDegree = 2)
    (irr : Irreducible (geometric (MvPolynomial.map red g))) (t m : ℕ) (x : Fin m → Vec R 2)
    (on : ∀ i, eval (x i) g = 0) (u : Finset (Fin m))
    (reg : ∀ i, i ∉ u → ∃ j, red (eval (x i) (pderiv j g)) ≠ 0) :
    let s := (m:ℝ)/((Fintype.card k : ℝ)+2)
    monomialIdeal x t ≤ (RingHom.ker red)^⌊m*s/2-u.card*s-2*m⌋₊ := by
  apply otherPrime_curveMinor_of_pointBound red sur nz g (by positivity) _ t m x on u reg
  refine ⟨Set.toFinite _,?_⟩
  have bound := finiteFieldQuadric_pointCount (n := 0) (MvPolynomial.map red g) deg irr
  simp only [zero_add,pow_one,pow_zero,mul_one] at bound
  exact_mod_cast bound

/-- Uniformly for good reductions of a degree-e affine plane curve, every
maximal minor gains the stated power of the good prime. The error includes
one average row load for each omitted row and a linear rounding term. -/
theorem otherPrime_curveMinor (ff : Claim.finiteFieldHypersurfaceCount) (e : ℕ) (he : 2 ≤ e) :
    ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ {R : Type} [CommRing R] [IsDedekindDomain R] (red : R →+* k), Function.Surjective red →
    RingHom.ker red ≠ ⊥ → ∀ (g : Poly R 2), (MvPolynomial.map red g).totalDegree = e →
    Irreducible (geometric (MvPolynomial.map red g)) →
    ∀ (t m : ℕ) (x : Fin m → Vec R 2), (∀ i, eval (x i) g = 0) → ∀ u : Finset (Fin m),
    (∀ i, i ∉ u → ∃ j, red (eval (x i) (pderiv j g)) ≠ 0) →
      let q : ℝ := Fintype.card k
      let s := (m:ℝ)/(q+C*q^(1/2:ℝ))
      monomialIdeal x t ≤ (RingHom.ker red)^⌊m*s/2-u.card*s-2*m⌋₊ := by
  obtain ⟨C,q₀,hC,hq,pts⟩ := ff 1 e (by decide) he
  refine ⟨C,q₀,hC,hq,?_⟩
  intro k _ _ large R _ _ red sur nz g deg irr t m x on u reg q s
  have count := pts k large _ deg irr
  let A := q+C*q^(1/2:ℝ)
  change CardBound _ (q^(1:ℕ)+C*q^(((1:ℕ):ℝ)-1/2)) at count
  rw [pow_one, Nat.cast_one, show (1:ℝ)-1/2=1/2 by norm_num] at count
  have posq : 0 < q := zero_lt_one.trans_le (hq.trans large)
  have pos : 0 < A := by dsimp [A]; positivity
  exact otherPrime_curveMinor_of_pointBound red sur nz g pos count t m x on u reg

/-- The two-parameter analogue for an affine cubic surface, with the
same ideal of original maximal minors and the actual discarded rows. -/
theorem otherPrime_surfaceMinor (ff : Claim.finiteFieldHypersurfaceCount) :
    ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ {R : Type} [CommRing R] [IsDedekindDomain R] (red : R →+* k), Function.Surjective red →
    RingHom.ker red ≠ ⊥ → ∀ (g : Poly R 3), (MvPolynomial.map red g).totalDegree = 3 →
    Irreducible (geometric (MvPolynomial.map red g)) →
    ∀ (t m : ℕ) (x : Fin m → Vec R 3), (∀ i, eval (x i) g = 0) → ∀ u : Finset (Fin m),
    (∀ i, i ∉ u → ∃ j, red (eval (x i) (pderiv j g)) ≠ 0) →
      let q : ℝ := Fintype.card k
      let s := Real.sqrt (2*m/(q^2+C*q^(3/2:ℝ)))
      monomialIdeal x t ≤ (RingHom.ker red)^⌊2/3*m*s-u.card*s-3*m⌋₊ := by
  obtain ⟨C,q₀,hC,hq,pts⟩ := ff 2 3 (by decide) (by decide)
  refine ⟨C,q₀,hC,hq,?_⟩
  intro k _ _ large R _ _ red sur nz g deg irr t m x on u reg q s
  have count := pts k large _ deg irr
  let A := q^2+C*q^(3/2:ℝ)
  change CardBound _ (q^2+C*q^((2:ℝ)-1/2)) at count
  rw [show (2:ℝ)-1/2=3/2 by norm_num] at count
  have posq : 0 < q := zero_lt_one.trans_le (hq.trans large)
  have pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨S,cap,cover,smooth⟩ := goodPrime_classes red g x on u reg count
  have bound := smoothResidues_minorIdeal red sur nz g x on S u cover smooth t ⌊s⌋₊
  simp only [surfaceJet_count] at bound
  exact bound.trans (Ideal.pow_le_pow_right (surfaceResidue_deficit m u.card S.card pos cap))

end DimensionGrowth
