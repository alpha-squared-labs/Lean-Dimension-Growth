/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The two reduced divisors in the parameter space for the scrolls
in the classification for a spanning singular component. Two principal charts with relatively prime masks
suffice to recover their global equation up to a nonzero scalar. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

omit [IsAlgClosed k] in
private theorem chartFactors_cancel (P Q D E : Poly k n) (masks : IsRelPrime D E)
    (first : P∣D*Q) (second : P∣E*Q) : P∣Q := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Poly k n)
  have unit : IsUnit (gcd D E) := masks (gcd_dvd_left ..) (gcd_dvd_right ..)
  exact (dvd_gcd first second).trans ((gcd_mul_right' Q D E).dvd.trans (associated_unit_mul_left Q _ unit).dvd)

omit [IsAlgClosed k] in
private theorem polynomialScalar_of_divisibility {A B : Poly k n} (ab : A∣B) (ba : B∣A) :
    ∃ c : k, c≠0 ∧ A=C c*B := by
  obtain ⟨u,eq⟩ := associated_of_dvd_dvd ba ab
  obtain ⟨c,nz,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c,isUnit_iff_ne_zero.mp nz,(eq.symm.trans (congrArg (B*·) hc)).trans (mul_comm ..)⟩

/-- The actual principal ideal of a polynomial on a principal open. -/
def chartPrincipalIdeal (mask f : Poly k n) : Ideal (Localization.Away mask) :=
  (Ideal.span {f}).map (algebraMap _ _)

/-- If both divisor equations cut reduced schemes on one chart,
equality of their geometric point sets there yields equality of their
localized ideals. All multiplicity assumptions are local to the chart. -/
theorem scrollDivisors_chart_eq_of_reduced (A B D : Poly k n)
    (redA : (chartPrincipalIdeal D A).IsRadical) (redB : (chartPrincipalIdeal D B).IsRadical)
    (same : ∀ x, eval x D≠0 → (eval x A=0 ↔ eval x B=0)) :
    chartPrincipalIdeal D A=chartPrincipalIdeal D B := by
  let f := algebraMap (Poly k n) (Localization.Away D)
  have incl (P Q : Poly k n) (red : (chartPrincipalIdeal D P).IsRadical)
      (on : ∀ x, eval x D≠0 → eval x P=0 → eval x Q=0) : chartPrincipalIdeal D Q≤chartPrincipalIdeal D P := by
    let I := Ideal.span ({P} : Set (Poly k n))
    have vanish : D*Q∈vanishingIdeal k (zeroLocus k I) := by
      intro x hx
      change eval x (D*Q)=0
      rw [map_mul]
      by_cases zero : eval x D=0
      · rw [zero,zero_mul]
      · rw [on x zero (hx _ (Ideal.mem_span_singleton_self P)),mul_zero]
    rw [vanishingIdeal_zeroLocus_eq_radical] at vanish
    obtain ⟨d,power⟩ := vanish
    have lifted : f (Q^d)∈chartPrincipalIdeal D P :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers D) (Localization.Away D) I _).mpr
        ⟨D^d,⟨d,rfl⟩,by simpa only [mul_pow] using power⟩
    have root : f Q∈(chartPrincipalIdeal D P).radical := ⟨d,by rwa [←map_pow]⟩
    rw [red.radical] at root
    rw [chartPrincipalIdeal,Ideal.map_span,Set.image_singleton,Ideal.span_le,Set.singleton_subset_iff]
    exact root
  exact le_antisymm (incl B A redB (fun x hx ↦ (same x hx).mpr))
    (incl A B redA (fun x hx ↦ (same x hx).mp))

omit [IsAlgClosed k] in
private theorem chartPrincipalIdeal_clear {D P Q : Poly k n}
    (incl : chartPrincipalIdeal D Q≤chartPrincipalIdeal D P) : ∃ d : ℕ, P∣D^d*Q := by
  have val := incl (Ideal.mem_map_of_mem (algebraMap _ (Localization.Away D)) (Ideal.mem_span_singleton_self Q))
  obtain ⟨_,⟨d,rfl⟩,mem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers D)
    (Localization.Away D) (Ideal.span {P}) Q).mp val
  exact ⟨d,Ideal.mem_span_singleton.mp mem⟩

omit [IsAlgClosed k] in
/-- Scheme-theoretic equality of the pulled-back divisors on the two
charts suffices on its own. There is no assumption of irreducibility
or global squarefreeness on the two equations. -/
theorem scrollDivisors_scalar_of_chartIdeals (A B D E : Poly k n) (masks : IsRelPrime D E)
    (first : chartPrincipalIdeal D A=chartPrincipalIdeal D B)
    (second : chartPrincipalIdeal E A=chartPrincipalIdeal E B) :
    ∃ c : k, c≠0 ∧ A=C c*B := by
  have div (P Q : Poly k n) (hD : chartPrincipalIdeal D Q≤chartPrincipalIdeal D P)
      (hE : chartPrincipalIdeal E Q≤chartPrincipalIdeal E P) : P∣Q := by
    obtain ⟨r,hr⟩ := chartPrincipalIdeal_clear hD
    obtain ⟨s,hs⟩ := chartPrincipalIdeal_clear hE
    exact chartFactors_cancel P Q _ _ (masks.pow_left.pow_right) hr hs
  exact polynomialScalar_of_divisibility (div _ _ first.ge second.ge) (div _ _ first.le second.le)

private theorem reducedPrincipal_chartDivisibility (A B D : Poly k n) (reduced : Squarefree A)
    (on : ∀ x, eval x D≠0 → eval x A=0 → eval x B=0) : A∣D*B := by
  let I : Ideal (Poly k n) := Ideal.span {A}
  have radical : I.IsRadical := isRadical_iff_span_singleton.mp reduced.isRadical
  have van : D*B∈vanishingIdeal k (zeroLocus k I) := by
    intro x hx
    change eval x (D*B)=0
    rw [map_mul]
    by_cases zero : eval x D=0
    · rw [zero,zero_mul]
    · rw [on x zero (hx _ (Ideal.mem_span_singleton_self A)),mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical,radical.radical] at van
  exact Ideal.mem_span_singleton.mp van

/-- Equality of the reduced hypersurfaces on a union of two charts
which misses no divisor gives equality of their equations up to a
nonzero scalar. Individual factors need not remain irreducible. -/
theorem reducedDivisors_scalar_of_twoCharts (A B D E : Poly k n)
    (redA : Squarefree A) (redB : Squarefree B) (masks : IsRelPrime D E)
    (on : ∀ x, eval x D≠0 ∨ eval x E≠0 → (eval x A=0 ↔ eval x B=0)) :
    ∃ c : k, c≠0 ∧ A=C c*B := by
  classical
  have divisibility (P Q : Poly k n) (red : Squarefree P)
      (inclusion : ∀ x, eval x D≠0 ∨ eval x E≠0 → eval x P=0 → eval x Q=0) : P∣Q := by
    have first := reducedPrincipal_chartDivisibility P Q D red (fun x h ↦ inclusion x (Or.inl h))
    have second := reducedPrincipal_chartDivisibility P Q E red (fun x h ↦ inclusion x (Or.inr h))
    exact chartFactors_cancel P Q D E masks first second
  exact polynomialScalar_of_divisibility (divisibility A B redA (fun x h ↦ (on x h).mp))
    (divisibility B A redB (fun x h ↦ (on x h).mpr))

omit [IsAlgClosed k] in
theorem conicScroll_masks {i j : Fin n} (ij : i≠j) :
    IsRelPrime (X i : Poly k n) (X j) :=
  (prime_X (R:=k) (i:=i)).irreducible.isRelPrime_iff_not_dvd.mpr (fun h ↦ ij (X_dvd_X.mp h))

omit [IsAlgClosed k] in
theorem segreScroll_masks (j : Fin 4 ↪ Fin n) :
    IsRelPrime (X (j 0)*X (j 2) : Poly k n) (X (j 1)*X (j 3)) := by
  have pair (i l : Fin 4) (il : i≠l) : IsRelPrime (X (j i) : Poly k n) (X (j l)) :=
    conicScroll_masks (fun eq ↦ il (j.injective eq))
  exact ((pair 0 1 (by decide)).mul_right (pair 0 3 (by decide))).mul_left
    ((pair 2 1 (by decide)).mul_right (pair 2 3 (by decide)))

/-- The two charts used on the symmetric rank-three parametrization.
The assertion applies to a reduced pullback even when it splits. -/
theorem conicScroll_chartProduct (H A B : Poly k n) {i j : Fin n} (diff : i≠j)
    (red : Squarefree H) (product : Squarefree (A*B))
    (on : ∀ x, x i≠0 ∨ x j≠0 → (eval x H=0 ↔ eval x A=0 ∨ eval x B=0)) :
    ∃ c : k, c≠0 ∧ H=C c*(A*B) := by
  apply reducedDivisors_scalar_of_twoCharts H (A*B) (X i) (X j) red product (conicScroll_masks diff)
  intro x openChart
  simpa only [map_mul,mul_eq_zero] using on x (by simpa only [eval_X] using openChart)

/-- Two of the four product charts suffice for the rank-four Segre
parametrization. The complement of their union has codimension two. -/
theorem segreScroll_chartProduct (H A B : Poly k n) (j : Fin 4 ↪ Fin n)
    (red : Squarefree H) (product : Squarefree (A*B))
    (on : ∀ x, (x (j 0)≠0 ∨ x (j 1)≠0) → (x (j 2)≠0 ∨ x (j 3)≠0) →
      (eval x H=0 ↔ eval x A=0 ∨ eval x B=0)) :
    ∃ c : k, c≠0 ∧ H=C c*(A*B) := by
  let D : Poly k n := X (j 0)*X (j 2)
  let E : Poly k n := X (j 1)*X (j 3)
  apply reducedDivisors_scalar_of_twoCharts H (A*B) D E red product (segreScroll_masks j)
  intro x openChart
  simp only [D,E,map_mul,eval_X,ne_eq,mul_eq_zero,not_or] at openChart
  have both : (x (j 0)≠0 ∨ x (j 1)≠0) ∧ (x (j 2)≠0 ∨ x (j 3)≠0) := by tauto
  simpa only [map_mul,mul_eq_zero] using on x both.1 both.2

end DimensionGrowth
