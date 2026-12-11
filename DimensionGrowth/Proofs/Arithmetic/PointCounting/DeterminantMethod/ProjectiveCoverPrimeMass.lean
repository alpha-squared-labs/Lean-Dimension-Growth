/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.PrimeIdealMertens
public import DimensionGrowth.Statements.Lattices
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeCertificates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverIntegralModel

/-! The prime mass lost to a single bad-reduction certificate. The
coefficient of log log of its norm is one, as required by the exact
projective cover degree. -/

@[expose] public noncomputable section
open NumberField Finset MvPolynomial
open scoped BigOperators Classical
namespace DimensionGrowth

/-- The constant is uniform over the certificate, the prime set and its
cut-off. Small prime divisors use Mertens up to 1+log N(a); larger ones
use the product over the distinct prime divisors of (a). -/
theorem projectiveCertificate_primeMass (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (0:ℝ), ∀ (a : 𝓞 K), a ≠ 0 → ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, P ≠ ⊥ ∧ P.IsMaximal) →
      ∑ P ∈ S.filter (fun P ↦ a ∈ P), Real.log P.absNorm/P.absNorm ≤
        Real.log (1+Real.log ((Ideal.span {a}).absNorm)) + C := by
  obtain ⟨c,cp,mertens⟩ := primeIdeal_firstMertens K
  refine ⟨c+1,by linarith,?_⟩
  intro a nz S primes
  let A : ℝ := (Ideal.span {a}).absNorm
  have ao : 1 ≤ A := by
    dsimp only [A]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nz))
  let L := 1+Real.log A
  have one : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg ao)
  have lp : 0 < L := zero_lt_one.trans_le one
  let small := (primesUpTo_finite K L).toFinset
  let large := S.filter (fun P ↦ L < (P.absNorm:ℝ))
  let weight (P : Ideal (𝓞 K)) : ℝ := Real.log P.absNorm / P.absNorm
  have wp (P : Ideal (𝓞 K)) : 0 ≤ weight P := by
    by_cases h : P.absNorm=0
    · simp [weight,h]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)) (Nat.cast_nonneg _)
  have lowerNorm (P) (hP : P ∈ large) : P.IsMaximal ∧ L ≤ P.absNorm :=
    ⟨(primes P (Finset.mem_filter.mp hP).1).2,(Finset.mem_filter.mp hP).2.le⟩
  have tail := certificate_primeLogLoss large a nz lp lowerNorm
  have tailOne : Real.log A/L ≤ 1 := (div_le_one lp).mpr (by dsimp [L]; linarith)
  let D := S.filter (fun P ↦ a ∈ P)
  have hi := mertens L one
  rw [finsum_mem_eq_finite_toFinset_sum _ (primesUpTo_finite K L)] at hi
  have lo : ∑ P ∈ small, weight P ≤ Real.log L + c := by
    change |(∑ P ∈ small, weight P)-Real.log L| ≤ c at hi
    linarith [(abs_le.mp hi).2]
  have sub : D.filter (fun P ↦ (P.absNorm:ℝ) ≤ L) ⊆ small := by
    intro P hP
    obtain ⟨inD,le⟩ := Finset.mem_filter.mp hP
    obtain ⟨nonzero,maximal⟩ := primes P (Finset.mem_filter.mp inD).1
    exact (primesUpTo_finite K L).mem_toFinset.mpr ⟨nonzero,maximal.isPrime,le⟩
  have equal : D.filter (fun P ↦ ¬(P.absNorm:ℝ) ≤ L) = large.filter (fun P ↦ a ∈ P) := by
    ext P
    simp only [D,large,Finset.mem_filter,not_le]
    tauto
  have parts := Finset.sum_filter_add_sum_filter_not D (fun P ↦ (P.absNorm:ℝ) ≤ L) weight
  rw [equal] at parts
  have head := (Finset.sum_le_sum_of_subset_of_nonneg (f := weight) sub (fun P _ _ ↦ wp P)).trans lo
  change ∑ P ∈ D, weight P ≤ Real.log L + (c+1)
  change ∑ P ∈ large.filter (fun P ↦ a ∈ P), weight P ≤ Real.log A/L at tail
  linarith only [head,tail,tailOne,parts]

/-- One certificate preserves geometric irreducibility of the balanced
integral model under every map to a field where the certificate is nonzero.
Its prime divisors have total logarithmic weight at most `log(1+log h)` plus
a constant depending on the number field, ambient dimension, degree and balance. -/
theorem projectiveBalanced_badPrimeMass (K : Type) [Field K] [NumberField K] (n δ : ℕ)
    (positive : 0 < δ) (A : ℝ) (unit : 1 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ Q : Poly (𝓞 K) n, let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric F) → largeCoefficients F (A*coeffHeight F) →
      ∃ a : 𝓞 K, a ≠ 0 ∧
        (∀ (k : Type) [Field k] (red : 𝓞 K →+* k), red a ≠ 0 →
          Irreducible (geometric (MvPolynomial.map red Q))) ∧
        ∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, P ≠ ⊥ ∧ P.IsMaximal) →
          ∑ P ∈ S.filter (fun P ↦ a ∈ P), Real.log P.absNorm/P.absNorm ≤
            Real.log (1+Real.log (coeffHeight F))+C := by
  obtain ⟨d,cert⟩ := otherPrime_reductionCertificate K n δ positive
  obtain ⟨c,cp,mass⟩ := projectiveCertificate_primeMass K
  let D := 1+(d:ℝ)*(1+Real.log (2*A))
  have ao : 1 ≤ 2*A := by linarith
  have kla := Real.log_nonneg ao
  have dp : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  refine ⟨Real.log D+c,add_nonneg (Real.log_nonneg dp) cp,?_⟩
  intro Q F hom irr bound
  let h := coeffHeight F
  have ho : 1 ≤ h := Height.one_le_mulHeight _
  have hp := zero_lt_one.trans_le ho
  have nz : Q ≠ 0 := fun zero ↦ irr.ne_zero (by change geometric (MvPolynomial.map _ Q)=0; simp [zero,geometric])
  have width : largeCoefficients F ((2*A)*h) := by
    intro z hz
    exact ⟨(bound z hz).1,fun v ↦ ((bound z hz).2 v).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)⟩
  have high : 2 ≤ (2*A)*h := (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) unit).trans
    (le_mul_of_one_le_right (zero_le_one.trans ao) ho)
  obtain ⟨⟨a,na,sa,good⟩,_⟩ := cert ((2*A)*h) Q high (hom.totalDegree nz) irr width
  refine ⟨a,na,fun k _ red ok ↦ (good k red ok).2,fun S primes ↦ ?_⟩
  have npos : 0 < ((Ideal.span {a}).absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp na)))
  have upper := Real.log_le_log npos sa
  rw [Real.log_pow,Real.log_mul (zero_lt_one.trans_le ao).ne' hp.ne'] at upper
  have lh := Real.log_nonneg ho
  have Dlo : (d:ℝ) ≤ D := by dsimp only [D]; nlinarith [mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) kla]
  have const : 1+(d:ℝ)*Real.log (2*A) ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg d (α:=ℝ)]
  have hl : 1+Real.log ((Ideal.span {a}).absNorm) ≤ D*(1+Real.log h) := by
    linarith [mul_le_mul_of_nonneg_right Dlo lh]
  have nOne : 1 ≤ ((Ideal.span {a}).absNorm:ℝ) := by exact_mod_cast (Nat.cast_pos.mp npos)
  have positive := Real.log_nonneg nOne
  have logbound := Real.log_le_log (by linarith : 0 < 1+Real.log ((Ideal.span {a}).absNorm)) hl
  rw [Real.log_mul (zero_lt_one.trans_le dp).ne' (by linarith : (1+Real.log h:ℝ) ≠ 0)] at logbound
  have all := mass a na S primes
  change _ ≤ Real.log (1+Real.log h)+(Real.log D+c)
  linarith only [all,logbound]

end DimensionGrowth
