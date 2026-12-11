/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.SmallDegreePlaneCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.VariableDegreeProjectiveCurves
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.NongeometricCurvePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Binyamini–Cluckers–Kato, Theorem 1, for arbitrary number fields,
with the published logarithmic exponent twelve and the original
embedded Hilbert degree. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The line case, including rational points spanning fewer than two directions. -/
theorem degreeOneCurve_heightCount (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ C≥(1:ℝ), ∀ (I : Ideal (Poly K (N+1))) (B : ℝ), IsProjectiveIdeal I → DimDegree I 1 1 →
      1≤B → CardBound (atHeight (idealPoints I) B) (C*B^2) := by
  obtain ⟨C,one,linear⟩ := linearSpacePoint_height_count K (N+1) 1
  refine ⟨2*C,by linarith,?_⟩
  intro I B hi degree bo
  let U := Submodule.span K (Projectivization.rep '' idealPoints I)
  have rank : finrank K U≤2 := curve_rationalSpan_rank I hi degree
  have inside : idealPoints I⊆linearPoints U := fun p hp ↦ Submodule.subset_span ⟨p,hp,rfl⟩
  by_cases low : finrank K U≤1
  · have sub : (atHeight (idealPoints I) B).Subsingleton := fun p hp q hq ↦
      linearPoints_subsingleton_of_small_rank U low (inside hp.1) (inside hq.1)
    have unit : (1:ℝ)≤2*C*B^2 := one_le_mul_of_one_le_of_one_le (by linarith : 1≤2*C) (one_le_pow₀ bo)
    exact ⟨sub.finite,(Nat.cast_le.mpr ((Set.ncard_le_one sub.finite).mpr sub)).trans (by simpa only [Nat.cast_one] using unit)⟩
  obtain ⟨fin,count⟩ := linear U (by omega) B bo
  have card := Set.ncard_le_ncard (show atHeight (idealPoints I) B⊆atHeight (linearPoints U) B from
    fun _ h ↦ ⟨inside h.1,h.2⟩) fin
  have bnd := add_le_add (le_self_pow₀ bo (by decide : 2≠0)) (div_le_self (sq_nonneg B)
    (show 1≤planeHeight U from Height.one_le_mulHeight _))
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr card).trans (count.trans ?_)⟩
  simpa only [pow_one] using (mul_le_mul_of_nonneg_left bnd (zero_le_one.trans one)).trans_eq (by ring :
    C*(B^2+B^2)=2*C*B^2)

/-- The full point bound in any fixed logarithmic range of degrees.
Inflating the projected height to B exp(E δ) costs exactly exp(2E)
in its power 2/δ, including when the degree itself varies. -/
theorem variableDegreeProjective_lowDegreeCount (K : Type) [Field K] [NumberField K] (N : ℕ)
    (D : ℝ) (dOne : 1≤D) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K (N+1))) (B : ℝ), IsProjectiveIdeal I →
      DimDegree I 1 δ → 2≤δ → 2≤B → (δ:ℝ)≤D*(1+Real.log B) →
      CardBound (atHeight (idealPoints I) B) (C*δ^2*B^(2/(δ:ℝ))*(Real.log (3*B))^9) := by
  obtain ⟨C,cOne,cover⟩ := smallDegreePlane_coverCost K
  let c := ((N+1:ℕ):ℝ)^Height.totalWeight K
  let d : ℝ := finrank ℚ K
  let E := 1+c+d
  let U := 1+E*D
  let P := C*Real.exp (2*E)*U^9
  have cp : 0<c := by dsimp [c]; positivity
  have dp : 0≤d := Nat.cast_nonneg _
  have eOne : 1≤E := by dsimp [E]; linarith
  have uOne : 1≤U := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans eOne) (zero_le_one.trans dOne))
  have ep := zero_le_one.trans eOne
  have pOne : 1≤P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le cOne
    ((Real.one_le_exp_iff).mpr (by linarith))) (one_le_pow₀ uOne)
  refine ⟨P,pOne,?_⟩
  intro δ I B hi degree dTwo bTwo small
  let a := 2/(δ:ℝ)
  let L := 1+Real.log B
  let T := B*Real.exp (E*δ)
  have δOne : (1:ℝ)≤δ := by exact_mod_cast (show 1≤δ by omega)
  have δpos := zero_lt_one.trans_le δOne
  have bp : 0<B := by linarith
  have bOne : 1≤B := by linarith
  have la := Real.log_nonneg bOne
  have lp : 1≤L := le_add_of_nonneg_right la
  have aa : 0≤a := div_nonneg (by norm_num) δpos.le
  have power := Real.one_le_rpow bOne aa
  have compare : L≤Real.log (3*B) := by
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) bp.ne']
    exact add_le_add ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le) le_rfl
  refine ⟨atHeight_finite _ _,?_⟩
  by_cases geom : primeGeometric I
  swap
  · obtain ⟨fin,num⟩ := nongeometricCurve_projectiveCount I hi degree geom
    have bnd := (Set.ncard_le_ncard (show atHeight (idealPoints I) B⊆idealPoints I from fun _ h ↦ h.1) fin).trans num
    have plus := le_mul_of_one_le_left (sq_nonneg (δ:ℝ)) pOne
    exact (show ((atHeight (idealPoints I) B).ncard:ℝ)≤(δ:ℝ)^2 by exact_mod_cast bnd).trans
      ((plus.trans (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans pOne) (sq_nonneg _)) power)).trans
      (le_mul_of_one_le_right (by positivity [zero_le_one.trans pOne]) (one_le_pow₀ (lp.trans compare))))
  have logEq : 1+Real.log T=L+E*δ := by
    rw [show T=B*Real.exp (E*δ) from rfl,Real.log_mul bp.ne' (Real.exp_pos _).ne',Real.log_exp]
    dsimp [L]; ring
  have big : 2≤T := bTwo.trans (le_mul_of_one_le_right bp.le
    ((Real.one_le_exp_iff).mpr (mul_nonneg ep δpos.le)))
  have cutoff : (δ:ℝ)≤3*(1+Real.log T) := by
    rw [logEq]
    linarith only [lp,le_mul_of_one_le_left δpos.le eOne,δpos]
  have lbound : 1+Real.log T≤U*Real.log (3*B) := by
    rw [logEq]
    exact (show L+E*δ≤U*L by dsimp [U]; linarith only [mul_le_mul_of_nonneg_left small ep]).trans
      (mul_le_mul_of_nonneg_left compare (zero_le_one.trans uOne))
  have powT : T^a=B^a*Real.exp (2*E) := by
    rw [show T=B*Real.exp (E*δ) from rfl,Real.mul_rpow bp.le (Real.exp_pos _).le,←Real.exp_mul]
    congr 2
    dsimp only [a]; field_simp
  obtain ⟨A,entries,finite,conductor⟩ := boundedBirationalProjection I hi geom degree (by omega)
  obtain ⟨F,kernel,hF⟩ := finiteProjection_equation I hi geom degree A finite conductor
  have height (p) (hp : p∈atHeight (idealPoints I) B) : Height.mulHeight (intMap A p.rep)≤T := by
    have hrep : Height.mulHeight p.rep=p.mulHeight := by
      simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
    have h := intMap_polynomialHeight A (by omega : 1≤δ) entries p.rep
    have coeff : c*(δ:ℝ)^finrank ℚ K≤Real.exp (E*δ) := by
      apply (Real.log_le_iff_le_exp (mul_pos cp (pow_pos δpos _))).mp
      rw [Real.log_mul cp.ne' (pow_pos δpos _).ne',show Real.log ((δ:ℝ)^finrank ℚ K)=d*Real.log δ from Real.log_pow ..]
      dsimp only [E]
      linarith only [Real.log_le_self cp.le,le_mul_of_one_le_right cp.le δOne,
        mul_le_mul_of_nonneg_left (Real.log_le_self δpos.le) dp,δpos]
    exact h.trans ((mul_le_mul coeff (hrep.trans_le hp.2) (Height.mulHeight_pos _).le (Real.exp_pos _).le).trans_eq (mul_comm ..))
  obtain ⟨r,cuts,rpos,cost,forms,covers⟩ := cover F T hF.1 hF.irreducible dTwo big cutoff
  have points := projectedCurve_properCoverCount I hi degree A F hF.1 kernel finite height cuts rpos forms covers
  have card : ((atHeight (idealPoints I) B).ncard:ℝ)≤((cuts.card:ℝ)*r)*δ := by
    exact_mod_cast points.trans_eq (Nat.mul_assoc ..).symm
  change (cuts.card:ℝ)*r≤C*δ*T^a*(1+Real.log T)^9 at cost
  rw [powT] at cost
  have logp := Real.log_nonneg (show 1≤T by linarith)
  have sum := cost.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [logp] : 0≤1+Real.log T) lbound 9)
    (by positivity [zero_le_one.trans cOne,Real.rpow_nonneg bp.le a]))
  exact card.trans ((mul_le_mul_of_nonneg_right sum δpos.le).trans_eq (by dsimp only [P,a]; ring))

/-- The projective conclusion of Binyamini–Cluckers–Kato, Theorem 1.
All degrees are allowed and the constant depends only on K and N. -/
theorem uniformProjectiveCurve_count (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K (N+1))) (B : ℝ), IsProjectiveIdeal I →
      DimDegree I 1 δ → 1≤δ → 2≤B →
      CardBound (atHeight (idealPoints I) B) (C*δ^2*B^(2/(δ:ℝ))*(Real.log (3*B))^12) := by
  obtain ⟨D,dOne,H,hOne,high⟩ := variableDegreeProjective_highDegreeCount K N
  obtain ⟨L,lOne,low⟩ := variableDegreeProjective_lowDegreeCount K N D dOne
  obtain ⟨P,pOne,line⟩ := degreeOneCurve_heightCount K N
  let C := max P (max H L)
  have pc : P≤C := le_max_left ..
  have hc : H≤C := (le_max_left ..).trans (le_max_right ..)
  have lc : L≤C := (le_max_right ..).trans (le_max_right ..)
  have cp := zero_le_one.trans (pOne.trans pc)
  refine ⟨C,pOne.trans pc,?_⟩
  intro δ I B hi deg dpos bTwo
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have logOne : 1≤Real.log (3*B) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (le_mul_of_one_le_right (by norm_num) bo))
  have grow := Real.one_le_rpow bo (show 0≤2/(δ:ℝ) by positivity)
  by_cases lineDegree : δ=1
  · subst δ
    apply (line I B hi deg bo).weaken
    simp only [Nat.cast_one,one_pow,mul_one,div_one,Real.rpow_two]
    exact (mul_le_mul_of_nonneg_right pc (sq_nonneg B)).trans
      (le_mul_of_one_le_right (mul_nonneg cp (sq_nonneg _)) (one_le_pow₀ logOne))
  by_cases large : D*(1+Real.log B)<δ
  · apply (high I B hi deg bTwo large).weaken
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
      (le_mul_of_one_le_right (mul_nonneg cp (sq_nonneg _)) grow)) (pow_nonneg (zero_le_one.trans logOne) _)
  apply (low I B hi deg (by omega) bTwo (le_of_not_gt large)).weaken
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lc (sq_nonneg _)) (zero_le_one.trans grow))
    (pow_le_pow_right₀ logOne (by decide : 9≤12)) (pow_nonneg (zero_le_one.trans logOne) _)
    (mul_nonneg (mul_nonneg cp (sq_nonneg _)) (zero_le_one.trans grow))

end DimensionGrowth
