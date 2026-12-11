/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverPrimeOrders
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverPrimeWindow
import Mathlib.Algebra.CharP.Lemmas

/-! The cumulative finite-place lower bound on the original ideal, for
balanced equations over a fixed number field and arbitrary degree. -/

@[expose] public noncomputable section
open NumberField MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem norm_le_of_elements {K : Type} [Field K] [NumberField K]
    {I P : Ideal (𝓞 K)} (np : I ≠ ⊥) (inside : I ≤ P) : P.absNorm ≤ I.absNorm :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp np)) (Ideal.absNorm_dvd_absNorm_of_le inside)

private theorem residueChar_large {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    {P : Ideal (𝓞 K)} (red : 𝓞 K →+* k) (ker : RingHom.ker red = P) (δ : ℕ)
    (size : (Ideal.span {(δ.factorial:𝓞 K)}).absNorm < P.absNorm) : δ < ringChar k := by
  by_contra! small
  have divides := Nat.dvd_factorial (Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite k)) small
  have vanish : red (δ.factorial:𝓞 K) = 0 := by rw [map_natCast]; exact (ringChar.spec k _).mpr divides
  have mem : (δ.factorial:𝓞 K) ∈ P := ker ▸ vanish
  have nz : (Ideal.span {(δ.factorial:𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr δ.factorial_ne_zero)
  exact size.not_ge (norm_le_of_elements nz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)))

private theorem projectiveRows_nonzero {K k : Type} [Field K] [NumberField K] [Field k]
    {n m : ℕ} {F : Poly K (n+1)} {B A : ℝ} (rows : ProjectiveCoverFrame F B A m)
    (P : Ideal (𝓞 K)) (red : 𝓞 K →+* k) (ker : RingHom.ker red = P)
    (size : A < (P.absNorm:ℝ)) (i : Fin m) : red ∘ rows.x i ≠ 0 := by
  intro z
  let I := Ideal.span (Set.range (rows.x i))
  have inside : I ≤ P := Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun j ↦ ker ▸ congrFun z j
  have nz : I ≠ ⊥ := fun zero ↦ rows.first_ne_zero i (by
    have mem : rows.x i 0 ∈ I := Ideal.subset_span (Set.mem_range_self _)
    simpa only [zero,Submodule.mem_bot] using mem)
  exact size.not_ge ((Nat.cast_le.mpr (norm_le_of_elements nz inside)).trans (rows.content i))

private theorem projectiveRows_integralRoots {K : Type} [Field K] [NumberField K]
    {n δ m : ℕ} (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous δ) {B A : ℝ}
    (rows : ProjectiveCoverFrame (MvPolynomial.map (algebraMap (𝓞 K) K) Q) B A m)
    (i : Fin m) : eval (rows.x i) Q = 0 := by
  let φ := algebraMap (𝓞 K) K
  apply (map_eq_zero_iff φ RingOfIntegers.coe_injective).mp
  obtain ⟨s,_,rel⟩ := rows.lifts i
  rw [map_eval,rel,(hom.map φ).eval_smul,show eval (rows.points i).val.rep (MvPolynomial.map φ Q) = 0
    from (rows.points i).property.1.1.1,mul_zero]

/-- For any original frame with m rows, one may sum up to any real
cutoff y ≥ 1. Every constant precedes the equation, the points, the
height bound, the column degree and the cutoff. -/
theorem projectiveBalanced_finiteLowerOfGoodCone (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 0 < e) (degree : 2 ≤ δ) (ff : finiteFieldGoodConeCountAt (e+1) δ)
    (A D : ℝ) (hA : 1 ≤ A) (hD : 1 ≤ D) :
    ∃ C ≥ (0:ℝ), ∀ Q : Poly (𝓞 K) (e+2), let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric F) → largeCoefficients F (D*coeffHeight F) →
      ∀ (T : ℝ) (m t : ℕ) (rows : ProjectiveCoverFrame F T A m) (y : ℝ), 1 ≤ y →
      let I := rowMinorIdeal (projectiveChartEvaluation rows.x t)
      I ≠ ⊥ → let M := (e:ℝ)/(e+1)*m*((e.factorial:ℝ)*m)^((e:ℝ)⁻¹)
        M*(Real.log y-Real.log (1+Real.log (coeffHeight F))-C)-C*(m*y) ≤ Real.log I.absNorm := by
  obtain ⟨c,q₀,cp,qone,order⟩ := projectiveGoodPrime_minorOrderOfGoodCone e δ dim degree ff
  obtain ⟨d,dp,certificate⟩ := projectiveBalanced_badPrimeMass K (e+2) δ (by omega) D hD
  let H := max (max A q₀) ((Ideal.span {(δ.factorial:𝓞 K)}).absNorm:ℝ)
  have cut : 1 ≤ H := (hA.trans (le_max_left ..)).trans (le_max_left ..)
  obtain ⟨U,up,window⟩ := projectivePrime_fullWindow K H cut
  let C := U+d+c*U+(e+1)*U
  have cp' : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,cp',?_⟩
  intro Q F hom irr width T m t rows y hy I nz M
  obtain ⟨a,_,preserve,loss⟩ := certificate Q hom irr width
  obtain ⟨S,primes,main,error,rounding⟩ := window (coeffHeight F) (Height.one_le_mulHeight _) d dp a loss y hy
  have localOrder (P) (hp : P ∈ S) : ∃ v : ℕ, I ≤ P^v ∧
      M/P.absNorm*(1-c/Real.sqrt P.absNorm)-(e+1)*m ≤ v := by
    obtain ⟨np,hp,avoid,large,_⟩ := primes P hp
    let : P.IsMaximal := hp
    let k := 𝓞 K ⧸ P
    let := Ideal.Quotient.field P
    let := Ring.HasFiniteQuotients.finiteQuotient np
    let := Fintype.ofFinite (𝓞 K ⧸ P)
    let red := Ideal.Quotient.mk P
    have ker : RingHom.ker red = P := Ideal.mk_ker
    have card : Fintype.card k = P.absNorm := by rw [←Nat.card_eq_fintype_card,←Ideal.absNorm_eq_natCard]
    have char := residueChar_large red ker δ (Nat.cast_lt.mp ((le_max_right ..).trans_lt large))
    have qo : q₀ ≤ Fintype.card k := card ▸ (((le_max_right A q₀).trans (le_max_left ..)).trans large.le)
    have reduction := preserve k red (fun z ↦ avoid (Ideal.Quotient.eq_zero_iff_mem.mp z))
    have h := order _ k red Ideal.Quotient.mk_surjective (ker ▸ np) char qo Q hom reduction m t rows.x
      (projectiveRows_integralRoots Q hom rows)
      (projectiveRows_nonzero rows P red ker (((le_max_left A q₀).trans (le_max_left ..)).trans_lt large))
    obtain ⟨v,iv,lower⟩ := h
    refine ⟨v,ker ▸ iv,?_⟩
    dsimp only [residueSize] at lower
    rw [card] at lower
    simpa only [M,mul_div_assoc] using lower
  choose v inc est using localOrder
  let V P := if hp : P ∈ S then v P hp else 0
  have total := projectiveMinor_primeOrderSum I nz S V fun P hp ↦
    ⟨(primes P hp).1,(primes P hp).2.1,by simpa only [V,dite_eq_left hp] using inc P hp⟩
  have mp : 0 ≤ M := by dsimp only [M]; positivity
  have scale : 0 ≤ (e+1:ℝ)*m := by positivity
  let w (P : Ideal (𝓞 K)) := Real.log P.absNorm/P.absNorm
  let err (P : Ideal (𝓞 K)) := Real.log P.absNorm/((P.absNorm:ℝ)*Real.sqrt P.absNorm)
  have term (P) (hP : P ∈ S) : M*w P-(M*c)*err P-((e+1:ℝ)*m)*Real.log P.absNorm ≤
      (V P:ℝ)*Real.log P.absNorm := by
    have one := cut.trans (primes P hP).2.2.2.1.le
    have scaled := mul_le_mul_of_nonneg_right (est P hP) (Real.log_nonneg one)
    change _ ≤ (V P:ℝ)*Real.log P.absNorm
    rw [show V P = v P hP from dite_eq_left hP]
    convert scaled using 1
    dsimp only [w,err]
    ring
  have sums := Finset.sum_le_sum term
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at sums
  change Real.log y-Real.log (1+Real.log (coeffHeight F))-(U+d) ≤ ∑ P ∈ S,w P at main
  change ∑ P ∈ S,err P ≤ U at error
  have key := sums.trans total
  have lower := mul_le_mul_of_nonneg_left main mp
  have errLoss := mul_le_mul_of_nonneg_left error (mul_nonneg mp cp)
  have roundLoss := mul_le_mul_of_nonneg_left rounding scale
  have weightC : U+d+c*U ≤ C := le_add_of_nonneg_right (mul_nonneg (by positivity) up)
  have rowC : ((e:ℝ)+1)*U ≤ C := by dsimp only [C]; linarith [mul_nonneg cp up]
  have rowsLoss := mul_le_mul_of_nonneg_right rowC (mul_nonneg (Nat.cast_nonneg m) (zero_le_one.trans hy))
  nlinarith only [key,lower,errLoss,roundLoss,rowsLoss,mul_le_mul_of_nonneg_left weightC mp]

theorem projectiveBalanced_finiteLowerOfCone (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 0 < e) (degree : 2 ≤ δ) (ff : finiteFieldConeCountAt (e+1) δ)
    (A D : ℝ) (hA : 1 ≤ A) (hD : 1 ≤ D) :
    ∃ C ≥ (0:ℝ), ∀ Q : Poly (𝓞 K) (e+2), let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric F) → largeCoefficients F (D*coeffHeight F) →
      ∀ (T : ℝ) (m t : ℕ) (rows : ProjectiveCoverFrame F T A m) (y : ℝ), 1 ≤ y →
      let I := rowMinorIdeal (projectiveChartEvaluation rows.x t)
      I ≠ ⊥ → let M := (e:ℝ)/(e+1)*m*((e.factorial:ℝ)*m)^((e:ℝ)⁻¹)
        M*(Real.log y-Real.log (1+Real.log (coeffHeight F))-C)-C*(m*y) ≤ Real.log I.absNorm :=
  projectiveBalanced_finiteLowerOfGoodCone K e δ dim degree (finiteFieldGoodConeCount_of_all ff) A D hA hD

theorem projectiveBalanced_finiteLower (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 0 < e) (degree : 2 ≤ δ) (ff : finiteFieldHypersurfaceCountAt (e+1) δ)
    (A D : ℝ) (hA : 1 ≤ A) (hD : 1 ≤ D) :
    ∃ C ≥ (0:ℝ), ∀ Q : Poly (𝓞 K) (e+2), let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric F) → largeCoefficients F (D*coeffHeight F) →
      ∀ (T : ℝ) (m t : ℕ) (rows : ProjectiveCoverFrame F T A m) (y : ℝ), 1 ≤ y →
      let I := rowMinorIdeal (projectiveChartEvaluation rows.x t)
      I ≠ ⊥ → let M := (e:ℝ)/(e+1)*m*((e.factorial:ℝ)*m)^((e:ℝ)⁻¹)
        M*(Real.log y-Real.log (1+Real.log (coeffHeight F))-C)-C*(m*y) ≤ Real.log I.absNorm :=
  projectiveBalanced_finiteLowerOfCone K e δ dim degree (finiteFieldConeCount_of_affine ff) A D hA hD

end DimensionGrowth
