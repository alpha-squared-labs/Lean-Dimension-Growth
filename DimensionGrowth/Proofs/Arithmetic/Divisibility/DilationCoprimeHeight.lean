/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DilationPrimeAvoidance
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DilatedHomogenization
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverIntegralModel
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.Tactic

/-! Exact gain in relative coefficient height under affine dilation.
The two tested coordinates consist of a dilated nonzero leading
coefficient and the integral value at the chosen translation. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

/-- If the second coordinate is coprime to l, the common ideal of
(lᵈb,c) contains b. Its norm cancels the factor contributed by b at
infinity, leaving the full relative norm of lᵈ. -/
theorem dilation_coprimePairHeight {K : Type} [Field K] [NumberField K]
    {l : ℕ} (nonzero : l≠0) (d : ℕ) {b c : 𝓞 K} (nb : b≠0) (coprime : IsCoprime (l:𝓞 K) c) :
    ((l:ℝ)^finrank ℚ K)^d ≤ Height.mulHeight (![(l:K)^d*(b:K),(c:K)] : Vec K 2) := by
  let z : Vec (𝓞 K) 2 := ![(l:𝓞 K)^d*b,c]
  let J := Ideal.span (Set.range z)
  let D := Ideal.span {b}
  have lne : (l:𝓞 K)≠0 := Nat.cast_ne_zero.mpr nonzero
  have nz : z≠0 := fun eq ↦ (mul_ne_zero (pow_ne_zero _ lne) nb) (congrFun eq 0)
  obtain ⟨u,v,bezout⟩ := (coprime.pow_left (m:=d))
  have inJ : b∈J := by
    have combo := J.add_mem (J.mul_mem_left u (Ideal.subset_span (Set.mem_range_self (f:=z) 0)))
      (J.mul_mem_left (v*b) (Ideal.subset_span (Set.mem_range_self (f:=z) 1)))
    change u*((l:𝓞 K)^d*b)+(v*b)*c∈J at combo
    convert combo using 1
    calc b = (u*(l:𝓞 K)^d+v*c)*b := by rw [bezout,one_mul]
         _ = _ := by ring
  have Dpos : 0<D.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (mt Ideal.span_singleton_eq_bot.mp nb))
  have norm : J.absNorm ≤ D.absNorm := Nat.le_of_dvd Dpos
    (Ideal.absNorm_dvd_absNorm_of_le (J.span_singleton_le_iff_mem.mpr inJ))
  have tuple : (fun i ↦ (z i:K))=(![(l:K)^d*(b:K),(c:K)] : Vec K 2) := by
    funext i; fin_cases i <;> simp [z]
  rw [←tuple]
  apply le_of_mul_le_mul_right ?_ (show 0<(D.absNorm:ℝ) from Nat.cast_pos.mpr Dpos)
  calc
    ((l:ℝ)^finrank ℚ K)^d*(D.absNorm:ℝ) =
        ∏ v : InfinitePlace K, v (z 0:K)^v.mult := by
      rw [show (D.absNorm:ℝ)=_ from absNorm_span_eq_abs_fieldNorm b,←InfinitePlace.prod_eq_abs_norm]
      change _=∏ v : InfinitePlace K, v ((l:K)^d*(b:K))^v.mult
      simp only [map_mul,map_pow,InfinitePlace.map_natCast,mul_pow,Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
      rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ∏ v : InfinitePlace K, (⨆ i, v (z i:K))^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (apply_nonneg ..) _) (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..)
        (Finite.le_ciSup (fun i ↦ v (z i:K)) 0) _)
    _ = Height.mulHeight (fun i ↦ (z i:K))*(J.absNorm:ℝ) := (integralTupleHeight z nz).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast norm) (Height.mulHeight_pos _).le

/-- A uniformly bounded-content integral scalar multiple exists for
every nonzero affine polynomial, with arbitrary field coefficients. -/
theorem dilation_affineIntegralModel (K : Type) [Field K] [NumberField K] :
    ∃ D ≥ (1:ℝ), ∀ {n : ℕ} (f : Poly K n), f≠0 →
      ∃ (Q : Poly (𝓞 K) n) (s : Kˣ), map (algebraMap (𝓞 K) K) Q = (s:K) • f ∧
        0<(affineCoefficientIdeal Q).absNorm ∧ ((affineCoefficientIdeal Q).absNorm:ℝ)≤D := by
  obtain ⟨D,one,balance⟩ := cubicFrame_balanceCoefficients K
  refine ⟨D,one,?_⟩
  intro n f nf
  obtain ⟨s,width⟩ := balance n f
  obtain ⟨Q,eq⟩ : (s:K) • f ∈ Set.range (map (algebraMap (𝓞 K) K)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨e,mem,rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_,(width e mem).1⟩,rfl⟩
  have nz : Q≠0 := fun e ↦ (smul_ne_zero s.ne_zero nf) (eq.symm.trans (by rw [e,map_zero]))
  obtain ⟨i,ni⟩ := exists_coeff_ne_zero nz
  have nonbot : affineCoefficientIdeal Q≠⊥ := by
    intro bot
    have inside : Q.coeff i∈affineCoefficientIdeal Q := Ideal.subset_span (Set.mem_range_self _)
    rw [bot] at inside
    exact ni inside
  refine ⟨Q,s,eq,Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nonbot),?_⟩
  have same : coeffHeight ((s:K) • f)=coeffHeight f := Finsupp.mulHeight_smul f.coeff s.ne_zero
  have cap := projectiveCoefficient_contentWidth Q nz
    (one_le_mul_of_one_le_of_one_le one (show 1≤coeffHeight f from Height.one_le_mulHeight _)) (eq ▸ width)
  rw [eq,same,mul_comm D] at cap
  exact le_of_mul_le_mul_left cap (show 0<coeffHeight f from Height.mulHeight_pos _)

/-- The two-coordinate height test uses fixed polynomial functionals.
The constant precedes the equation, its integral scalar multiple,
the prime and the chosen translation. -/
theorem dilation_exactCoefficientHeight (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (f : Poly K n) (Q : Poly (𝓞 K) n) (s : Kˣ),
      map (algebraMap (𝓞 K) K) Q=(s:K) • f → f.totalDegree≤d → homogeneousComponent d f≠0 →
      ∀ (l : ℕ), l≠0 → ∀ a : Vec (𝓞 K) n, IsCoprime (l:𝓞 K) (eval a Q) →
        ((l:ℝ)^finrank ℚ K)^d ≤ C*coeffHeight (dilatedHomogenization f d (l:K) (fun i ↦ (a i:K))) := by
  let I := Option (AffineTerms n d)
  let boundary : Poly K (n+1) →ₐ[K] Poly K n := aeval (Fin.append X (fun _ : Fin 1 ↦ MvPolynomial.C 0))
  let test (i : I) : Poly K (n+1) →ₗ[K] K := i.elim
    (aeval (R:=K) (Fin.append (0 : Vec K n) (1 : Vec K 1))).toLinearMap
    (fun e ↦ (lcoeff K e.val).comp boundary.toLinearMap)
  obtain ⟨C,one,bnd⟩ := fixedPolynomialFunctionals_height test d
  refine ⟨C,one,?_⟩
  intro f Q s model deg top l nl a coprime
  let φ := algebraMap (𝓞 K) K
  let A : Vec K n := φ ∘ a
  let G := dilatedHomogenization f d (l:K) A
  obtain ⟨j,nj⟩ := exists_coeff_ne_zero top
  have which : j.degree=d := by by_contra bad; exact nj (by simp [coeff_homogeneousComponent,bad])
  let e : AffineTerms n d := ⟨j,mem_jetExponents.mpr (by simp [which])⟩
  let b := Q.coeff j
  let c := eval a Q
  have bval : (b:K)=(s:K)*f.coeff j := by
    simpa only [smul_eq_C_mul,coeff_C_mul,coeff_map] using
      congrArg (fun g : Poly K n ↦ g.coeff j) model
  have nb : b≠0 := by
    have fn : f.coeff j≠0 := by simpa [coeff_homogeneousComponent,which] using nj
    intro z
    exact (mul_ne_zero s.ne_zero fn) (bval.symm.trans (by simp [z]))
  have cval : (c:K)=(s:K)*eval A f := by
    change φ (eval a Q)=_
    rw [map_eval,show map φ Q = _ from model,smul_eq_C_mul,map_mul,eval_C]
  let pick : Fin 2 → I := ![some e,none]
  have read : ![(l:K)^d*(b:K),(c:K)] = (s:K) • (fun i ↦ test (pick i) G) := by
    funext i
    fin_cases i
    · change (l:K)^d*(b:K)=(s:K)*(freezeTrailing (0 : Vec K 1) G).coeff j
      simp only [G,dilatedHomogenization_boundary,coeff_C_mul,coeff_homogeneousComponent,which,ite_true,bval]
      ring
    · change (c:K)=(s:K)*eval (Fin.append (0 : Vec K n) (fun _ ↦ 1)) (dilatedHomogenization f d (l:K) A)
      rw [dilatedHomogenization_eval,smul_zero,one_smul,zero_add,homogenized_atOne f deg,cval]
  have lower := dilation_coprimePairHeight nl d nb coprime
  rw [read,Height.mulHeight_smul_eq_mulHeight _ s.ne_zero] at lower
  exact (lower.trans (Height.mulHeight_comp_le pick (fun i ↦ test i G))).trans
    (bnd G (dilatedHomogenization_homogeneous ..).totalDegree_le)

end DimensionGrowth
