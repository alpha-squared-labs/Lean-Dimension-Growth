/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.TraceFrequencies
public import DimensionGrowth.Statements.Poisson
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Poisson summation for product weights in fixed integral-basis coordinates. -/

public noncomputable section
open FourierTransform NumberField
open scoped BigOperators SchwartzMap Real nonZeroDivisors

namespace DimensionGrowth

private theorem integerSamples_summable (f : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℤ ↦ f (n:ℝ) :=
  summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2))
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

private theorem twistedIntegerPoisson (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    let g := fun n : ℤ ↦ (Real.fourierChar (-((n:ℝ)*t)):ℂ) * f n
    let F := fun n : ℤ ↦ 𝓕 f ((n:ℝ)+t)
    Summable g ∧ Summable F ∧ (∑' n, g n) = ∑' n, F n := by
  intro g F
  let χ := fun x : ℝ ↦ (Real.fourierChar (-(x*t)):ℂ)
  have hχ : χ.HasTemperateGrowth := by
    change (fun x : ℝ ↦ (Real.fourierChar (-(x*t)):ℂ)).HasTemperateGrowth
    simp only [Real.fourierChar_apply]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  let G := SchwartzMap.smulLeftCLM ℂ χ f
  have hg (x : ℝ) : G x = χ x * f x := SchwartzMap.smulLeftCLM_apply_apply hχ f x
  have hF (u : ℝ) : 𝓕 G u = 𝓕 f (u+t) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
    congr 1
    ext x
    rw [hg, mul_add, neg_add, AddChar.map_add_eq_mul, mul_smul]
    rfl
  refine ⟨(integerSamples_summable G).congr (fun n ↦ hg n),
    (integerSamples_summable (𝓕 G)).congr (fun n ↦ hF n), ?_⟩
  simpa only [zero_add, AddCircle.coe_zero, AddCircle.fourier_eval_zero, mul_one, hF, hg] using
    G.tsum_eq_tsum_fourier 0

private theorem productSeries {m : ℕ} {α : Fin m → Type*} (f : (i : Fin m) → α i → ℂ)
    (h : ∀ i, Summable (f i)) :
    HasSum (fun x : (i : Fin m) → α i ↦ ∏ i, f i (x i)) (∏ i, ∑' z, f i z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ht := ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)
    let e := Fin.consEquiv α
    have hs := summable_mul_of_summable_norm (h 0).norm ht.summable.norm
    rw [← e.hasSum_iff, Fin.prod_univ_succ]
    convert ((h 0).hasSum.mul ht hs) using 1
    funext z
    simp [e, Fin.prod_univ_succ]

/-- Twisted Poisson summation on ℤᵐ, with absolute convergence on both sides.
For a tensor weight in an integral basis, each finite-field character gives
one such vector of real shifts. Each integer vector on the right is retained. -/
theorem productWeightPoisson {m : ℕ} (f : Fin m → 𝓢(ℝ, ℂ)) (t : Fin m → ℝ) :
    let g := fun x : Fin m → ℤ ↦ ∏ i, (Real.fourierChar (-((x i:ℝ)*t i)):ℂ) * f i (x i)
    let F := fun y : Fin m → ℤ ↦ ∏ i, 𝓕 (f i) ((y i:ℝ)+t i)
    Summable (fun x ↦ ‖g x‖) ∧ Summable (fun y ↦ ‖F y‖) ∧ (∑' x, g x) = ∑' y, F y := by
  intro g F
  have h (i) := twistedIntegerPoisson (f i) (t i)
  have hl := productSeries _ (fun i ↦ (h i).1)
  have hr := productSeries _ (fun i ↦ (h i).2.1)
  exact ⟨hl.summable.norm, hr.summable.norm,
    hl.tsum_eq.trans ((Finset.prod_congr rfl fun i _ ↦ (h i).2.2).trans hr.tsum_eq.symm)⟩

variable {K : Type} [Field K] [NumberField K]

private theorem negativeTracePhase {r : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive)
    (ξ : K) (hξ : ξ ∈ dualIdeal Q) (x : 𝓞 K) :
    ψ (-(traceFrequency Q hQ ψ hψ ξ hξ * Ideal.Quotient.mk Q x)) =
      ∏ j, (Real.fourierChar (-((b.equivFun x j:ℝ)*(Algebra.trace ℚ K (ξ*(b j:K)):ℝ))):ℂ) := by
  have h := traceFrequency_phase Q hQ ψ hψ ξ hξ (-x)
  rw [map_neg (Ideal.Quotient.mk Q), mul_neg, RingOfIntegers.coe_eq_algebraMap,
    map_neg (algebraMap (𝓞 K) K), mul_neg, map_neg (Algebra.trace ℚ K), TauCeti.expCircle_coe] at h
  rw [h, trace_mul_eq_sum_basis b ξ x]
  simp_rw [Real.fourierChar_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar Poisson summation in an integral basis of an arbitrary number
field. The translates of ℤʳ are the trace coordinates of all the lifts of
the chosen finite frequency. Lebesgue measure is normalized in this basis. -/
theorem traceProductPoisson {r : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive)
    (ξ : K) (hξ : ξ ∈ dualIdeal Q) (f : Fin r → 𝓢(ℝ, ℂ)) :
    let l := traceFrequency Q hQ ψ hψ ξ hξ
    let W := fun x : 𝓞 K ↦ (∏ j, f j (b.equivFun x j)) * ψ (-(l*Ideal.Quotient.mk Q x))
    let F := fun m : Fin r → ℤ ↦ ∏ j, 𝓕 (f j) ((m j:ℝ)+(Algebra.trace ℚ K (ξ*(b j:K)):ℝ))
    HasSum W (∑' m, F m) ∧ Summable (fun m ↦ ‖F m‖) := by
  intro l W F
  let t := fun j ↦ (Algebra.trace ℚ K (ξ*(b j:K)):ℝ)
  obtain ⟨hs, hF, he⟩ := productWeightPoisson f t
  refine ⟨b.equivFun.symm.toEquiv.hasSum_iff.mp ((he ▸ hs.of_norm.hasSum).congr_fun ?_), hF⟩
  intro m
  change (∏ j, f j (b.equivFun (b.equivFun.symm m) j)) *
    ψ (-(l*Ideal.Quotient.mk Q (b.equivFun.symm m))) = _
  rw [negativeTracePhase b Q hQ ψ hψ ξ hξ, b.equivFun.apply_symm_apply, Finset.prod_mul_distrib,
    mul_comm]

private abbrev FrequencyCoset (ξ : K) :=
  {z : K // z-ξ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)}

private theorem traceCosetPoisson {r : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive)
    (ξ : K) (hξ : ξ ∈ dualIdeal Q) (f : Fin r → 𝓢(ℝ, ℂ)) :
    let l := traceFrequency Q hQ ψ hψ ξ hξ
    let W := fun x : 𝓞 K ↦ (∏ j, f j (b.equivFun x j)) * ψ (-(l*Ideal.Quotient.mk Q x))
    let F := fun y : FrequencyCoset ξ ↦ ∏ j, 𝓕 (f j) (Algebra.trace ℚ K ((y:K)*(b j:K)):ℝ)
    HasSum W (∑' y, F y) ∧ Summable F := by
  intro l W F
  obtain ⟨e, he⟩ := traceCoset_coordinates b ξ
  obtain ⟨hW, hF⟩ := traceProductPoisson b Q hQ ψ hψ ξ hξ f
  rw [← e.tsum_eq F, ← e.summable_iff]
  have h (m) : F (e m) = ∏ j, 𝓕 (f j) ((m j:ℝ)+(Algebra.trace ℚ K (ξ*(b j:K)):ℝ)) := by
    simp only [F, he, Rat.cast_add, Rat.cast_intCast]
  exact ⟨by simpa only [h] using hW, hF.of_norm.congr (fun m ↦ (h m).symm)⟩

/-- Exact Poisson expansion for the original weighted sum on (𝓞 K)ⁿ with a
product Schwartz weight in a fixed integral basis. Each residue parameter
retains its full translate of the inverse different in the frequency lattice.
The basis gives the measure in which the integer lattice has covolume one. -/
private theorem weightPoissonByResidue {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ ≠ 1) :
    letI := Ideal.Quotient.field Q
    ∃ τ : (𝓞 K ⧸ Q) → K, (∀ l, ∃ ht : τ l ∈ dualIdeal Q,
      traceFrequency Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) (τ l) ht = l) ∧
    ∀ (f : Fin n → Fin r → 𝓢(ℝ, ℂ)) (g : Vec (𝓞 K ⧸ Q) n → ℂ),
      let red := fun x : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (x i)
      let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, f i j (b.equivFun (x i) j)
      let F := fun (l : Vec (𝓞 K ⧸ Q) n)
        (y : (i : Fin n) → {z : K // z-τ (l i) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)}) ↦
          ∏ i, ∏ j, 𝓕 (f i j) (Algebra.trace ℚ K ((y i : K)*(b j:K)):ℝ)
      (∀ l, Summable (fun y ↦ ‖F l y‖)) ∧
      HasSum (fun x ↦ W x * g (red x))
        ((∑ l, (∑' y, F l y) * singleFT ψ g l) / (Q.absNorm:ℂ)^n) := by
  classical
  let := Ideal.Quotient.field Q
  have hp := AddChar.IsPrimitive.of_ne_one hψ
  choose τ hτ hl using traceFrequency_surjective Q hQ ψ hp
  refine ⟨τ, fun l ↦ ⟨hτ l, hl l⟩, ?_⟩
  intro f g red W F
  have scalar (l : 𝓞 K ⧸ Q) (i : Fin n) := traceCosetPoisson b Q hQ ψ hp (τ l) (hτ l) (f i)
  simp only [hl] at scalar
  have hseries (l : Vec (𝓞 K ⧸ Q) n) : Summable (F l) ∧
      HasSum (fun x ↦ W x * ψ (-dot l (red x))) (∑' y, F l y) := by
    have rhs := productSeries _ (fun i ↦ (scalar (l i) i).2)
    have lhs := productSeries _ (fun i ↦ (scalar (l i) i).1.summable)
    refine ⟨rhs.summable, ?_⟩
    rw [show (∑' y, F l y) = _ from rhs.tsum_eq,
      ← Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ ↦ (scalar (l i) i).1.tsum_eq)]
    apply lhs.congr_fun
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    let z := fun i ↦ -(l i * red x i)
    have hz (s : Finset (Fin n)) : ψ (∑ i ∈ s, z i) = ∏ i ∈ s, ψ (z i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
    exact (Finset.sum_neg_distrib (s := Finset.univ) (f := fun i ↦ l i * red x i)) ▸ hz _
  refine ⟨fun l ↦ (hseries l).1.norm, ?_⟩
  apply ((hasSum_sum (s := Finset.univ) (fun l _ ↦
    (hseries l).2.mul_right (singleFT ψ g l))).div_const ((Q.absNorm:ℂ)^n)).congr_fun
  intro x
  have hc := finiteFourierCompletion ψ hψ {x} red W g
  simpa only [Finset.sum_singleton, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    using hc

private theorem traceFrequency_partition {n : ℕ} (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hp : ψ.IsPrimitive)
    (τ : (𝓞 K ⧸ Q) → K) (ht : ∀ l, τ l ∈ dualIdeal Q)
    (hl : ∀ l, traceFrequency Q hQ ψ hp (τ l) (ht l) = l) :
    ∃ e : (Σ l : Vec (𝓞 K ⧸ Q) n, (i : Fin n) → FrequencyCoset (τ (l i))) ≃ Vec (dualIdeal Q) n,
      ∀ p i, ((e p i):K) = (p.2 i:K) ∧ traceFrequency Q hQ ψ hp (e p i) (e p i).property = p.1 i := by
  have hD : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ dualIdeal Q := by
    intro x hx
    exact (FractionalIdeal.mem_dual (FractionalIdeal.coeIdeal_ne_zero.mpr hQ)).mpr fun z hz ↦
      (FractionalIdeal.mem_dual one_ne_zero).mp hx z (FractionalIdeal.coeIdeal_le_one hz)
  let U := Σ l : Vec (𝓞 K ⧸ Q) n, (i : Fin n) → FrequencyCoset (τ (l i))
  let lift (p : U) (i : Fin n) : dualIdeal Q :=
    ⟨(p.2 i:K), by simpa using (dualIdeal Q).coeToSubmodule.add_mem (hD (p.2 i).property) (ht (p.1 i))⟩
  let red (x : Vec (dualIdeal Q) n) := fun i ↦ traceFrequency Q hQ ψ hp (x i) (x i).property
  have hr (p : U) (i) : red (lift p) i = p.1 i :=
    ((traceFrequency_eq_iff Q hQ ψ hp _ _ (lift p i).property (ht _)).mpr (p.2 i).property).trans (hl _)
  have hinj : Function.Injective lift := by
    rintro ⟨l,y⟩ ⟨l',y'⟩ he
    have h : l = l' := (funext (hr ⟨l,y⟩)).symm.trans ((congrArg red he).trans (funext (hr ⟨l',y'⟩)))
    subst l'
    congr 1
    exact funext fun i ↦ Subtype.ext (congrArg (fun a : dualIdeal Q ↦ (a:K)) (congrFun he i))
  have hsur : Function.Surjective lift := by
    intro x
    refine ⟨⟨red x, fun i ↦ ⟨(x i:K), ?_⟩⟩, rfl⟩
    exact (traceFrequency_eq_iff Q hQ ψ hp _ _ (x i).property (ht _)).mp (hl _).symm
  exact ⟨Equiv.ofBijective lift ⟨hinj, hsur⟩, fun p i ↦ ⟨rfl, hr p i⟩⟩

/-- The Poisson identity of the two-prime differencing estimate on the entire trace-dual lattice of Q, for
an integral-basis product weight. The dual sum is absolutely convergent and
uses the character parameter of each actual lift, with lattice covolume one
in these coordinates. The character on the finite transform has positive sign. -/
theorem numberFieldWeightPoisson {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ ≠ 1)
    (f : Fin n → Fin r → 𝓢(ℝ, ℂ)) (g : Vec (𝓞 K ⧸ Q) n → ℂ) :
    letI := Ideal.Quotient.field Q
    let red := fun x : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (x i)
    let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, f i j (b.equivFun (x i) j)
    let param := fun y : Vec (dualIdeal Q) n ↦ fun i ↦
      traceFrequency Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) (y i) (y i).property
    let term := fun y ↦ (∏ i, ∏ j, 𝓕 (f i j) (Algebra.trace ℚ K ((y i:K)*(b j:K)):ℝ)) *
      singleFT ψ g (param y)
    Summable (fun y ↦ ‖term y‖) ∧
      HasSum (fun x ↦ W x * g (red x)) ((∑' y, term y) / (Q.absNorm:ℂ)^n) := by
  classical
  let := Ideal.Quotient.field Q
  intro red W param term
  obtain ⟨τ, hτ, hpoisson⟩ := weightPoissonByResidue (n := n) b Q hQ ψ hψ
  choose ht hl using hτ
  obtain ⟨e, he⟩ := traceFrequency_partition (n := n) Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) τ ht hl
  let F (l : Vec (𝓞 K ⧸ Q) n) (y : (i : Fin n) → FrequencyCoset (τ (l i))) :=
    ∏ i, ∏ j, 𝓕 (f i j) (Algebra.trace ℚ K ((y i:K)*(b j:K)):ℝ)
  obtain ⟨habs, hsum⟩ := hpoisson f g
  have heq (p) : term (e p) = F p.1 p.2 * singleFT ψ g p.1 := by
    have hparam : param (e p) = p.1 := funext fun i ↦ (he p i).2
    simp only [term, hparam, F, fun i ↦ (he p i).1]
  have hs (l) : Summable (fun y ↦ F l y * singleFT ψ g l) := (habs l).of_norm.mul_right _
  let raw (p : Σ l : Vec (𝓞 K ⧸ Q) n, (i : Fin n) → FrequencyCoset (τ (l i))) := term (e p)
  have hrow (l : Vec (𝓞 K ⧸ Q) n) : Summable (fun y ↦ raw ⟨l,y⟩) :=
    (hs l).congr (fun y ↦ (heq ⟨l,y⟩).symm)
  have hsigma : Summable (fun p ↦ ‖raw p‖) :=
    (summable_sigma_of_nonneg (f := fun p ↦ ‖raw p‖) (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun l ↦ (hrow l).norm, (hasSum_fintype _).summable⟩
  refine ⟨e.summable_iff.mp hsigma, ?_⟩
  have htotal : (∑' y, term y) = ∑ l, (∑' y, F l y) * singleFT ψ g l := calc
    _ = ∑' p, raw p := (e.tsum_eq term).symm
    _ = ∑' l, ∑' y, raw ⟨l,y⟩ := Summable.tsum_sigma' hrow hsigma.of_norm
    _ = _ := by simp only [raw, heq, tsum_mul_right]; exact tsum_fintype _
  exact htotal.symm ▸ hsum

/-- Specialization of weighted Poisson summation to the shifted correlation of the two-prime
differencing estimate. -/
theorem numberFieldCorrelationPoisson {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ ≠ 1)
    (f : Fin n → Fin r → 𝓢(ℝ, ℂ)) (g : Vec (𝓞 K ⧸ Q) n → ℂ) (h : Vec (𝓞 K) n) :
    letI := Ideal.Quotient.field Q
    let red := fun x : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (x i)
    let W := fun x : Vec (𝓞 K) n ↦ ∏ i, ∏ j, f i j (b.equivFun (x i) j)
    let param := fun y : Vec (dualIdeal Q) n ↦ fun i ↦
      traceFrequency Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) (y i) (y i).property
    let term := fun y ↦ (∏ i, ∏ j, 𝓕 (f i j) (Algebra.trace ℚ K ((y i:K)*(b j:K)):ℝ)) *
      correlationFT ψ g (red h) (param y)
    Summable (fun y ↦ ‖term y‖) ∧
      HasSum (fun x ↦ W x * (g (red x + red h) * g (red x))) ((∑' y, term y) / (Q.absNorm:ℂ)^n) := by
  let redh := fun i ↦ Ideal.Quotient.mk Q (h i)
  exact numberFieldWeightPoisson b Q hQ ψ hψ f (fun x ↦ g (x+redh) * g x)

/-- Absolute Poisson completion for a residue kernel depending on the
actual displacement. This permits individual scalar pieces of a correlation. -/
theorem shiftKernelAverage_le_poissonMass {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (w : 𝓢(ℝ, ℂ)) (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ ≠ 1) (g : Vec (𝓞 K ⧸ Q) n → Vec (𝓞 K ⧸ Q) n → ℂ)
    (H : Finset (Vec (𝓞 K) n)) (L t : ℝ) (hL : 0 < L) (ht : 0 < t) :
    letI := Ideal.Quotient.field Q
    let red := fun x : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (x i)
    let C := fun h : Vec (𝓞 K) n ↦ ∑' x : Vec (𝓞 K) n,
      (∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)) *
        g (red h) (red x)
    let v := fun x : Vec (𝓞 K ⧸ Q) (n+n) ↦ singleFT ψ (g (front x)) (back x)
    let mass := fun z : H × Vec (dualIdeal Q) n ↦
      ‖normalizedPoissonWeight b w Q L t ht z.1.val z.2‖ *
      ‖v (poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2)‖
    Summable mass ∧ (∑ h ∈ H, ‖C h‖)/L^n ≤ ∑' z, mass z := by
  classical
  let := Ideal.Quotient.field Q
  intro red C v mass
  let q := (Q.absNorm : ℝ)
  let f (h : Vec (𝓞 K) n) (i : Fin n) (j : Fin r) :=
    scaledCorrelationWeight w t ht (b.equivFun (h i) j : ℝ)
  let I := Vec (dualIdeal Q) n
  let param (y : I) := fun i ↦ traceFrequency Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) (y i) (y i).property
  let term (h : Vec (𝓞 K) n) (y : I) :=
    (∏ i, ∏ j, 𝓕 (f h i j) (basisTrace b (y i) j)) * singleFT ψ (g (red h)) (param y)
  have hs (h) := numberFieldWeightPoisson b Q hQ ψ hψ (f h) (g (red h))
  have hnorm (h : H) (y : I) : mass (h,y) = ‖term h.val y‖/(L^n*q^n) := by
    have hp (x : Vec (𝓞 K) n) : v (poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) x y) =
        singleFT ψ (g (red x)) (param y) := by
      have hf (a l : Vec (𝓞 K ⧸ Q) n) : front (Fin.append a l) = a :=
        funext fun i ↦ Fin.append_left a l i
      have hb (a l : Vec (𝓞 K ⧸ Q) n) : back (Fin.append a l) = l :=
        funext fun i ↦ Fin.append_right a l i
      change singleFT ψ (g (front (Fin.append (red x) (param y))))
        (back (Fin.append (red x) (param y))) = _
      rw [hf, hb]
    simp only [mass, hp, normalizedPoissonWeight, term, f, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, Complex.norm_natCast, q]
    ring
  have hab (h : H) : Summable (fun y ↦ mass (h,y)) := by
    simp_rw [hnorm h]
    exact ((hs h.val).1.div_const _)
  have hsall := (summable_prod_of_nonneg (f := mass) (fun z ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    ⟨hab, (hasSum_fintype _).summable⟩
  refine ⟨hsall, ?_⟩
  rw [hsall.tsum_prod, tsum_fintype, Finset.sum_div, ← Finset.sum_coe_sort]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have he : C h.val = (∑' y, term h.val y)/(Q.absNorm:ℂ)^n := (hs h.val).2.tsum_eq
  rw [he, norm_div, norm_pow, Complex.norm_natCast]
  simp_rw [hnorm h]
  rw [tsum_div_const, div_div, mul_comm ((Q.absNorm:ℝ)^n)]
  exact div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm (hs h.val).1)
    (mul_nonneg (pow_nonneg hL.le _) (pow_nonneg (Nat.cast_nonneg _) _))

/-- The left side is exactly the normalized sum of the absolute original
correlations in the two-prime differencing estimate. Its majorant uses the weights and joint parameters in
the arithmetic conclusion of `Claim.displacementBudget`. -/
theorem correlationAverage_le_poissonMass {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (w : 𝓢(ℝ, ℂ)) (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ ≠ 1) (g : Vec (𝓞 K ⧸ Q) n → ℂ)
    (H : Finset (Vec (𝓞 K) n)) (L t : ℝ) (hL : 0 < L) (ht : 0 < t) :
    letI := Ideal.Quotient.field Q
    let red := fun x : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (x i)
    let C := fun h : Vec (𝓞 K) n ↦ ∑' x : Vec (𝓞 K) n,
      (∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)) *
        (g (red x + red h) * g (red x))
    let v := fun x : Vec (𝓞 K ⧸ Q) (n+n) ↦ correlationFT ψ g (front x) (back x)
    let mass := fun z : H × Vec (dualIdeal Q) n ↦
      ‖normalizedPoissonWeight b w Q L t ht z.1.val z.2‖ *
      ‖v (poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2)‖
    Summable mass ∧ (∑ h ∈ H, ‖C h‖)/L^n ≤ ∑' z, mass z :=
  shiftKernelAverage_le_poissonMass b w Q hQ ψ hψ (fun h x ↦ g (x+h)*g x) H L t hL ht

end DimensionGrowth
