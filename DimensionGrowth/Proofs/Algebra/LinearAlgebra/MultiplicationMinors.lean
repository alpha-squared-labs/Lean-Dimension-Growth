/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalProperties.Basic

/-! Finite-place content of the multiplication matrix in the weighted
determinant bound. No single coefficient has to generate the content
simultaneously at every prime. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators Classical Pointwise
namespace DimensionGrowth

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def affineCoefficientIdeal (g : Poly R n) : Ideal R := Ideal.span (Set.range g.coeff)

def rowMinorIdeal {ι κ : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι κ R) : Ideal R :=
  Ideal.span (Set.range (rowMinor A))

def filteredMultiplication (g : Poly R n) (h e : ℕ) : Matrix (AffineTerms n h) (AffineTerms n (h+e)) R :=
  of fun i j ↦ (monomial i.val 1*g).coeff j.val

theorem map_rowMinorIdeal {ι κ : Type*} [Fintype ι] [DecidableEq ι] (φ : R →+* S) (A : Matrix ι κ R) :
    Ideal.map φ (rowMinorIdeal A) = rowMinorIdeal (A.map φ) := by
  rw [rowMinorIdeal,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f ↦ Ideal.span (Set.range f)) (funext fun c ↦ (rowMinor_map φ A c).symm)

theorem map_affineCoefficientIdeal (φ : R →+* S) (g : Poly R n) :
    Ideal.map φ (affineCoefficientIdeal g) = affineCoefficientIdeal (MvPolynomial.map φ g) := by
  rw [affineCoefficientIdeal,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f ↦ Ideal.span (Set.range f)) (funext fun d ↦ (coeff_map φ g d).symm)

theorem map_filteredMultiplication (φ : R →+* S) (g : Poly R n) (h e : ℕ) :
    (filteredMultiplication g h e).map φ = filteredMultiplication (MvPolynomial.map φ g) h e := by
  ext i j
  change φ ((monomial i.val 1*g).coeff j.val) = (monomial i.val 1*(MvPolynomial.map φ g)).coeff j.val
  rw [← coeff_map,map_mul,map_monomial,map_one]

/-- Over a field, a relation among the rows is a nonzero-degree-bounded
polynomial multiplied by g. The coefficient chart contains the whole product. -/
theorem filteredMultiplication_independent {k : Type} [Field k] {g : Poly k n} {e : ℕ}
    (deg : g.totalDegree ≤ e) (nz : g ≠ 0) (h : ℕ) : LinearIndependent k (filteredMultiplication g h e).row := by
  refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
  let f := affineFromCoefficients c
  have df : (f*g).totalDegree ≤ h+e := (totalDegree_mul ..).trans (add_le_add (degree_affineFromCoefficients c) deg)
  have all (j : AffineTerms n (h+e)) : (f*g).coeff j.val = 0 := by
    have id : f*g = ∑ a : AffineTerms n h, c a • (monomial a.val 1*g) := by
      dsimp [f,affineFromCoefficients]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [← smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one]
    have row := congrFun zero j
    rw [id,coeff_sum]
    simpa [filteredMultiplication,Finset.sum_apply,smul_eq_mul] using row
  have prod : f*g = 0 := by
    rw [← affineFromCoefficients_recover (f*g) df]
    simp [all,affineFromCoefficients]
  have nf := (mul_eq_zero.mp prod).resolve_right nz
  simpa [f,coeff_affineFromCoefficients] using congrArg (fun p : Poly k n ↦ p.coeff i.val) nf

private theorem primitive_minorIdeal (g : Poly R n) (h e : ℕ) (deg : g.totalDegree ≤ e)
    (unit : affineCoefficientIdeal g = ⊤) : rowMinorIdeal (filteredMultiplication g h e) = ⊤ := by
  by_contra bad
  obtain ⟨P,maxP,inc⟩ := Ideal.exists_le_maximal _ bad
  let := maxP
  let := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  have nz : MvPolynomial.map φ g ≠ 0 := by
    intro z
    have sub : affineCoefficientIdeal g ≤ P := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa [φ,coeff_map] using congrArg (fun f : Poly (R ⧸ P) n ↦ f.coeff i) z
    exact maxP.ne_top (top_unique (unit ▸ sub))
  have dφ : (MvPolynomial.map φ g).totalDegree ≤ e := (Finset.sup_mono (support_map_subset φ g)).trans deg
  obtain ⟨c,hc⟩ := some_minor_ne_zero _ (filteredMultiplication_independent dφ nz h)
  rw [← map_filteredMultiplication,rowMinor_map] at hc
  exact hc (Ideal.Quotient.eq_zero_iff_mem.mpr (inc (Ideal.subset_span (Set.mem_range_self c))))

theorem span_scaled_family {ι : Type*} (z : R) (f : ι → R) :
    Ideal.span (Set.range (fun i ↦ z*f i)) = Ideal.span {z} * Ideal.span (Set.range f) := by
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  simp [eq_comm]

theorem affineCoefficientIdeal_C_mul (z : R) (g : Poly R n) :
    affineCoefficientIdeal (C z*g) = Ideal.span {z} * affineCoefficientIdeal g := by
  dsimp only [affineCoefficientIdeal]
  rw [← span_scaled_family z g.coeff]
  exact congrArg (fun f ↦ Ideal.span (Set.range f)) (funext fun d ↦ coeff_C_mul d z g)

private theorem scaled_minorIdeal (z : R) (g : Poly R n) (h e : ℕ) :
    rowMinorIdeal (filteredMultiplication (C z*g) h e) =
    Ideal.span {z^(Fintype.card (AffineTerms n h))} * rowMinorIdeal (filteredMultiplication g h e) := by
  have rel : filteredMultiplication (C z*g) h e = z • filteredMultiplication g h e := by
    ext i j
    change (monomial i.val 1*(C z*g)).coeff j.val = z*((monomial i.val 1*g).coeff j.val)
    rw [mul_left_comm,coeff_C_mul]
  have minors (c : AffineTerms n h → AffineTerms n (h+e)) :
      rowMinor (filteredMultiplication (C z*g) h e) c =
      z^(Fintype.card (AffineTerms n h))*rowMinor (filteredMultiplication g h e) c := by
    rw [rel]
    exact det_smul _ z
  simp only [rowMinorIdeal,funext minors,span_scaled_family]

private theorem principalContent_minors [IsDomain R] [IsPrincipalIdealRing R] (g : Poly R n)
    (h e : ℕ) (nz : g ≠ 0) (deg : g.totalDegree ≤ e) :
    rowMinorIdeal (filteredMultiplication g h e) = (affineCoefficientIdeal g)^(Fintype.card (AffineTerms n h)) := by
  let J := affineCoefficientIdeal g
  let z := Submodule.IsPrincipal.generator J
  have span : Ideal.span {z} = J := Ideal.span_singleton_generator _
  have divides : C z ∣ g := (C_dvd_iff_dvd_coeff z g).mpr fun i ↦
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨g',fac⟩ := divides
  have ng' : g' ≠ 0 := fun h ↦ nz (by simp [fac,h])
  have nC : C z ≠ (0 : Poly R n) := fun h ↦ nz (by simp [fac,h])
  have nZ : z ≠ 0 := fun eq ↦ nC (by simp [eq])
  have d' : g'.totalDegree ≤ e := by simpa [fac,totalDegree_mul_of_isDomain nC ng'] using deg
  have eq : Ideal.span {z}*affineCoefficientIdeal g' = Ideal.span {z}*⊤ := by
    rw [← affineCoefficientIdeal_C_mul,← fac,span,Ideal.mul_top]
  have prim := (Ideal.span_singleton_mul_right_inj nZ).mp eq
  rw [← show J = affineCoefficientIdeal g from rfl,← span,Ideal.span_singleton_pow,fac,
    scaled_minorIdeal,primitive_minorIdeal g' h e d' prim,Ideal.mul_top]

/-- For every nonzero integral equation over any number field, the ideal of
the maximal multiplication minors equals the indicated power of its content.
This also covers reduction of the degree or a nonprincipal global content. -/
theorem filteredMultiplication_minorContent {K : Type} [Field K] [NumberField K]
    (g : Poly (Integers K) n) (h e : ℕ) (nz : g ≠ 0) (deg : g.totalDegree ≤ e) :
    rowMinorIdeal (filteredMultiplication g h e) = (affineCoefficientIdeal g)^(Fintype.card (AffineTerms n h)) := by
  apply Ideal.eq_of_localization_maximal
  intro P mx
  let L := Localization.AtPrime P
  let φ := algebraMap (Integers K) L
  have nP : P ≠ ⊥ := NeZero.ne P
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Integers K) nP L
  have inj := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have nonzero := (map_ne_zero_iff (MvPolynomial.map φ) (MvPolynomial.map_injective φ inj)).mpr nz
  have degree : (MvPolynomial.map φ g).totalDegree ≤ e := (Finset.sup_mono (support_map_subset φ g)).trans deg
  change Ideal.map φ _ = Ideal.map φ _
  rw [map_rowMinorIdeal,map_filteredMultiplication,Ideal.map_pow,map_affineCoefficientIdeal]
  exact principalContent_minors _ h e nonzero degree

end DimensionGrowth
