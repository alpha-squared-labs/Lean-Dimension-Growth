/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatPowerFibers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.FinitePowerTraceSpectrum
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Arithmetic spectrum of the Fermat line over an arbitrary finite field.
Passing to a cyclotomic extension makes every Gauss character available.
All positive trace powers descend the degree and absolute values, even when
several reciprocal roots have equal powers over the splitting field. -/
@[expose] public noncomputable section
open scoped Classical
open Polynomial
namespace DimensionGrowth
open BettiPhaseGraph
variable {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) {d : ℕ}

abbrev fermatLineL (d : ℕ) := polynomialPhaseL ψ ((X : k[X])^(d+1))
abbrev FermatLineRoots (d : ℕ) := (fermatLineL ψ d).reverse.roots

private theorem fermatLine_rational (nt : ψ ≠ 1) (tame : ((d+1 : ℕ) : k) ≠ 0) :
    HasRationalPhaseL (phaseClosedPointCoeff (polynomialPhaseWeight ψ ((X : k[X])^(d+1)))) (fermatLineL ψ d) 1 :=
  additiveLine_rationalL ψ nt ((X : k[X])^(d+1)) (by simpa only [natDegree_X_pow] using tame)

theorem fermatLine_trace (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0) (E : Type) [Field E] [Fintype E]
    [Algebra k E] : (∑ x : E, ψ (Algebra.trace k E (x^(d+1)))) =
      -∑ z : FermatLineRoots ψ d, (z:ℂ)^(Module.finrank k E) := by
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := k) (M := E)).ne'
  change Module.finrank k E = n+1 at h
  have trace := (fermatLine_rational ψ nt tame).trace n
  rw [← h,polynomialPhase_closedPointTrace E] at trace
  have one : (1 : ℂ[X]).reverse = 1 := by simpa only [C_1] using (reverse_C (1 : ℂ))
  have : IsEmpty (1 : ℂ[X]).reverse.roots := ⟨fun z ↦ by
    have hz : (z:ℂ) ∈ (1 : ℂ[X]).reverse.roots := Multiset.coe_mem
    simp [one] at hz⟩
  simpa [aeval_X,reciprocalPowerSum,FermatLineRoots,fermatLineL] using trace

private theorem fermatLine_nonzero (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0)
    (z : FermatLineRoots ψ d) : (z:ℂ) ≠ 0 := by
  let P := fermatLineL ψ d
  have p0 : P.coeff 0 = 1 := (fermatLine_rational ψ nt tame).1
  have nz : P ≠ 0 := fun h ↦ by simp [h] at p0
  have ev : P.reverse.IsRoot (z:ℂ) := isRoot_of_mem_roots Multiset.coe_mem
  intro h
  rw [h,zero_isRoot_iff_coeff_zero_eq_zero,coeff_zero_reverse] at ev
  exact (leadingCoeff_ne_zero.mpr nz) ev

private theorem cyclotomicMoments (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (χ : MulChar L ℂ) (ord : orderOf χ = d+1) (n : ℕ) :
    (∑ z : FermatLineRoots ψ d, ((z:ℂ)^(Module.finrank k L))^(n+1)) =
      ∑ j : Fin d, (-gaussSum (χ^(j.val+1)) (extendChar (E := L) ψ))^(n+1) := by
  let p := ringChar L
  let : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let M := FiniteField.Extension L p (n+1)
  let : Fintype M := Fintype.ofFinite _
  let : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  let : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq' rfl
  have rank : Module.finrank L M = n+1 := FiniteField.finrank_extension L p (n+1)
  have add : extendChar (E := L) ψ ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨b,hb⟩ := Algebra.trace_surjective k L a
    exact AddChar.ne_one_iff.mpr ⟨b,by simpa only [extendChar,AddChar.coe_mk,hb] using ha⟩
  have base := fermatLine_trace ψ nt tame M
  have ext := monomialPhase_gaussSpectrum M χ ord (extendChar (E := L) ψ) add
  simp only [extendChar,AddChar.coe_mk,Algebra.trace_trace] at ext
  rw [← Module.finrank_mul_finrank k L M,rank] at base
  rw [rank] at ext
  simpa only [extendChar,pow_mul,neg_inj] using base.symm.trans ext

/-- For exponent d+1 prime to the characteristic the arithmetic line
spectrum has exactly d reciprocal roots, all of absolute value √q. -/
theorem fermatLine_pureSpectrum (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0) :
    Fintype.card (FermatLineRoots ψ d) = d ∧
    ∀ z : FermatLineRoots ψ d, ‖(z:ℂ)‖ = Real.sqrt (Fintype.card k) := by
  classical
  let : NeZero ((d+1 : ℕ):k) := ⟨tame⟩
  let L := CyclotomicField (d+1) k
  let : FiniteDimensional k L := IsCyclotomicExtension.finiteDimensional {(d+1)} k L
  let : Finite L := Module.finite_of_finite k
  let : Fintype L := Fintype.ofFinite _
  have div : d+1 ∣ Fintype.card L-1 := by
    have prim := IsCyclotomicExtension.zeta_spec (d+1) k L
    exact prim.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _ (prim.isUnit (Nat.succ_ne_zero _)).ne_zero)
  obtain ⟨χ,ord⟩ := MulChar.exists_mulChar_orderOf L div (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _))
  let θ := extendChar (E := L) ψ
  have add : θ ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨b,hb⟩ := Algebra.trace_surjective k L a
    exact AddChar.ne_one_iff.mpr ⟨b,by simpa only [θ,extendChar,AddChar.coe_mk,hb] using ha⟩
  let a (z : FermatLineRoots ψ d) := (z:ℂ)^Module.finrank k L
  let b (j : Fin d) := -gaussSum (χ^(j.val+1)) θ
  have norms (j : Fin d) : ‖b j‖ = Real.sqrt (Fintype.card L) := by
    have hχ : χ^(j.val+1) ≠ 1 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j.val+1 < d+1))
      (ord ▸ orderOf_dvd_of_pow_eq_one h)
    exact (norm_neg _).trans (gaussSum_norm_eq_sqrt hχ add)
  have an (z) : a z ≠ 0 := pow_ne_zero _ (fermatLine_nonzero ψ nt tame z)
  have bn (j) : b j ≠ 0 := norm_ne_zero_iff.mp ((norms j).trans_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).ne'
  have moments := cyclotomicMoments ψ nt tame L χ ord
  refine ⟨(powerTraces_card an bn moments).trans (Fintype.card_fin d), fun z ↦ ?_⟩
  have count := powerTraces_fiber_card (a := a) (b := b) moments (an z)
  have pos : 0 < (Finset.univ.filter (fun t ↦ a t = a z)).card := Finset.card_pos.mpr ⟨z,by simp⟩
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (count ▸ pos)
  have equal := congrArg norm (Finset.mem_filter.mp hj).2
  change ‖b j‖ = ‖(z:ℂ)^Module.finrank k L‖ at equal
  have sqrtPow (r : ℕ) : Real.sqrt ((Fintype.card k:ℝ)^r) = (Real.sqrt (Fintype.card k))^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) r),ih,pow_succ]
  rw [norms,norm_pow,Module.card_eq_pow_finrank (K := k) (V := L),Nat.cast_pow,sqrtPow] at equal
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) Module.finrank_pos.ne').mp equal.symm

theorem fermatLine_degree (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0) :
    (fermatLineL ψ d).natDegree = d := by
  let P := fermatLineL ψ d
  have p0 : P.coeff 0 = 1 := (fermatLine_rational ψ nt tame).1
  have low := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simp [p0] : P.coeff 0 ≠ 0)
  have card := (fermatLine_pureSpectrum ψ nt tame).1
  change Fintype.card P.reverse.roots = d at card
  simpa only [Multiset.card_coe,← (IsAlgClosed.splits P.reverse).natDegree_eq_card_roots,
    reverse_natDegree,low,Nat.sub_zero] using card

end DimensionGrowth
