/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreePlaneCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.ProjectedCurveCover
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.NongeometricCurvePoints
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineLineBox
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The large-degree projective curve estimate in every ambient
dimension. The constants are chosen before the degree and the curve. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem ambientProjectivePointBound (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ D≥(1:ℝ), ∀ (S : Set (Point K (N+1))) (B : ℝ), 1≤B →
      CardBound (atHeight S B) (D*B^(N+1)) := by
  obtain ⟨D,one,all⟩ := linearSpacePoint_height_count K (N+1) N
  let U : Submodule K (Vec K (N+1)) := ⊤
  have rank : finrank K U=N+1 := by rw [show U=⊤ from rfl,finrank_top,finrank_fin_fun]
  refine ⟨2*D,by linarith,?_⟩
  intro S B bOne
  obtain ⟨fin,size⟩ := all U rank B bOne
  have incl : atHeight S B⊆atHeight (linearPoints U) B :=
    fun p hp ↦ ⟨show p.rep∈U from Submodule.mem_top,hp.2⟩
  have left : B^N≤B^(N+1) := pow_le_pow_right₀ bOne (Nat.le_succ N)
  have right : B^(N+1)/planeHeight U≤B^(N+1) := div_le_self (pow_nonneg (zero_le_one.trans bOne) _)
    (show 1≤planeHeight U from Height.one_le_mulHeight _)
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard incl fin)).trans (size.trans ?_)⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add left right) (zero_le_one.trans one)).trans_eq (by ring)

/-- For each fixed number field and ambient dimension there is a fixed
multiple of 1+log B above which every integral projective curve satisfies
the uniform degree-squared bound with logarithmic exponent twelve. -/
theorem variableDegreeProjective_highDegreeCount (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ D≥(1:ℝ), ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K (N+1))) (B : ℝ),
      IsProjectiveIdeal I → DimDegree I 1 δ → 2≤B → D*(1+Real.log B)<δ →
      CardBound (atHeight (idealPoints I) B) (C*δ^2*(Real.log (3*B))^12) := by
  obtain ⟨C,cOne,B₀,bTwo,cover⟩ := variableDegreePlane_cover K
  obtain ⟨P,pOne,ambient⟩ := ambientProjectivePointBound K N
  let c := ((N+1:ℕ):ℝ)^Height.totalWeight K
  let scale := max c B₀
  let e := (N+1)*finrank ℚ K+1
  let U := 1+Real.log scale+e
  let A := max P (C*U^12)
  have ap : 1≤A := pOne.trans (le_max_left ..)
  have so : 1≤scale := (show (1:ℝ)≤B₀ by linarith).trans (le_max_right ..)
  have sp := zero_lt_one.trans_le so
  have us : 1≤U := by dsimp only [U]; linarith only [Real.log_nonneg so,Nat.cast_nonneg e (α:=ℝ)]
  refine ⟨3*U,by linarith,A,ap,?_⟩
  intro δ I B hi degree bOne high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  let L := 1+Real.log B
  have lo : 1≤L := le_add_of_nonneg_right (Real.log_nonneg bo)
  have dgt : (1:ℝ)<δ := by
    change 3*U*L<(δ:ℝ) at high
    linarith only [high,one_le_mul_of_one_le_of_one_le us lo]
  have dTwo : 2≤δ := by exact_mod_cast dgt
  have dOne : (1:ℝ)≤δ := dgt.le
  have lg : L≤Real.log (3*B) := by
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) bp.ne']
    exact add_le_add ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le) le_rfl
  have spare : A*(δ:ℝ)^2 ≤ A*δ^2*(Real.log (3*B))^12 :=
    le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans ap) (sq_nonneg _)) (one_le_pow₀ (lo.trans lg))
  refine ⟨atHeight_finite _ _,?_⟩
  by_cases geom : primeGeometric I
  swap
  · obtain ⟨fin,num⟩ := nongeometricCurve_projectiveCount I hi degree geom
    have bound := (Set.ncard_le_ncard (show atHeight (idealPoints I) B⊆idealPoints I from fun _ h ↦ h.1) fin).trans num
    exact (show ((atHeight (idealPoints I) B).ncard:ℝ)≤(δ:ℝ)^2 by exact_mod_cast bound).trans
      ((le_mul_of_one_le_left (sq_nonneg _) ap).trans spare)
  by_cases moderate : (δ:ℝ)≤B^(N+1)
  swap
  · have bound := (ambient (idealPoints I) B bo).2
    apply bound.trans (_root_.le_trans ?_ spare)
    exact mul_le_mul (le_max_left ..) ((le_of_not_ge moderate).trans (le_self_pow₀ dOne (by decide : 2≠0)))
      (pow_nonneg bp.le _) (zero_le_one.trans ap)
  let T := scale*B^e
  have ht : B₀≤T := (le_max_right c B₀).trans (le_mul_of_one_le_right sp.le (one_le_pow₀ bo))
  have logT : 1+Real.log T ≤ U*L := by
    change 1+Real.log (scale*B^e)≤(1+Real.log scale+e)*L
    rw [Real.log_mul sp.ne' (pow_pos bp _).ne',Real.log_pow]
    have h₁ := le_mul_of_one_le_right (show 0≤1+Real.log scale by linarith only [Real.log_nonneg so]) lo
    have h₂ := mul_le_mul_of_nonneg_left (show Real.log B≤L by dsimp [L]; linarith) (Nat.cast_nonneg e (α:=ℝ))
    linarith only [h₁,h₂]
  have thresh : 3*(1+Real.log T)<δ :=
    (mul_le_mul_of_nonneg_left logT (by norm_num : (0:ℝ)≤3)).trans_lt (by simpa only [mul_assoc] using high)
  obtain ⟨A₀,entries,finite,conductor⟩ := boundedBirationalProjection I hi geom degree (by omega)
  obtain ⟨F,kernel,hF⟩ := finiteProjection_equation I hi geom degree A₀ finite conductor
  obtain ⟨cuts,num,forms,covers⟩ := cover T ht F hF.1 hF.irreducible.ne_zero thresh
  have height (p) (hp : p∈atHeight (idealPoints I) B) : Height.mulHeight (intMap A₀ p.rep)≤T := by
    have hrep : Height.mulHeight p.rep=p.mulHeight := by
      simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
    have bound := intMap_polynomialHeight A₀ (by omega : 1≤δ) entries p.rep
    change _≤c*(δ:ℝ)^finrank ℚ K*Height.mulHeight p.rep at bound
    apply bound.trans
    calc
      _ ≤ scale*(B^(N+1))^finrank ℚ K*B :=
        mul_le_mul (mul_le_mul (le_max_left ..) (pow_le_pow_left₀ (Nat.cast_nonneg _) moderate _)
          (pow_nonneg (Nat.cast_nonneg _) _) sp.le) (hrep.trans_le hp.2) (Height.mulHeight_pos _).le
          (mul_nonneg sp.le (pow_nonneg (pow_nonneg bp.le _) _))
      _ = T := by rw [←pow_mul,mul_assoc,←pow_succ]
  have size := projectedCurve_coverCount I hi degree A₀ F hF.1 hF.irreducible.ne_zero kernel finite
    height cuts (by omega : 0<δ-1) (by omega : δ-1<δ) forms covers
  have count : ((atHeight (idealPoints I) B).ncard:ℝ)≤(cuts.card:ℝ)*(δ:ℝ)^2 := by
    have cost : (δ-1)*δ≤δ^2 := by simpa only [pow_two] using Nat.mul_le_mul_right δ (Nat.sub_le δ 1)
    exact_mod_cast size.trans (Nat.mul_le_mul_left _ cost)
  have num' : (cuts.card:ℝ)≤A*(Real.log (3*B))^12 := by
    apply num.trans
    calc
      _ ≤ C*(U*Real.log (3*B))^12 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [Real.log_nonneg ((show 1≤B₀ by linarith).trans ht)])
          (logT.trans (mul_le_mul_of_nonneg_left lg (zero_le_one.trans us))) 12) (zero_le_one.trans cOne)
      _ = (C*U^12)*(Real.log (3*B))^12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans (lo.trans lg)) _)
  exact count.trans ((mul_le_mul_of_nonneg_right num' (sq_nonneg _)).trans_eq (by ring))

/-- In the last-coordinate affine chart the stated relative integral
box maps injectively into the projective ball of the same height. -/
theorem curveIntegralChart_cardLe {K : Type} [Field K] [NumberField K] {N : ℕ}
    (I : Ideal (Poly K (N+1))) (hi : IsProjectiveIdeal I) {B : ℝ} (one : 1≤B) :
    let S := {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}
    S.Finite ∧ S.ncard≤(atHeight (idealPoints I) B).ncard := by
  intro S
  have maps : Set.MapsTo integralChartPoint S (atHeight (idealPoints I) B) := by
    rintro x ⟨box,on⟩
    refine ⟨integralChartPoint_ideal hi on,?_⟩
    have size : Height.mulHeight (Fin.snoc (α:=fun _ ↦ K) x 1)≤B := by
      apply height_of_integralWidth _ one
      intro i
      cases i using Fin.lastCases with
      | last => simpa [integralWidth] using (show IsIntegral ℤ (1:K) ∧ 1≤B from ⟨isIntegral_one,one⟩)
      | cast j => simpa only [Fin.snoc_castSucc] using (show integralWidth (x j) B from ⟨box.1 j,box.2 j⟩)
    simpa only [integralChartPoint,dilationPoint,Projectivization.mulHeight_mk,dilationVector,sub_zero,
      Fin.append_right_eq_snoc] using size
  have finite := atHeight_finite (idealPoints I) B
  exact ⟨finite.of_injOn maps integralChartPoint_injective.injOn,
    Set.ncard_le_ncard_of_injOn integralChartPoint maps integralChartPoint_injective.injOn finite⟩

/-- The same bound applies to Corollary 12's original integral box,
uniformly in the large-degree range even without the factor B^(1/δ). -/
theorem variableDegreeAffine_highDegreeCount (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∃ D≥(1:ℝ), ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K (N+1))) (B : ℝ),
      IsProjectiveIdeal I → DimDegree I 1 δ → 2≤B → D*(1+Real.log B)<δ →
      CardBound {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}
        (C*δ^2*(Real.log (3*B))^12) := by
  obtain ⟨D,d,C,c,count⟩ := variableDegreeProjective_highDegreeCount K N
  refine ⟨D,d,C,c,?_⟩
  intro δ I B hi degree two high
  have chart := curveIntegralChart_cardLe I hi (by linarith : 1≤B)
  exact ⟨chart.1,(Nat.cast_le.mpr chart.2).trans (count I B hi degree two high).2⟩

end DimensionGrowth
