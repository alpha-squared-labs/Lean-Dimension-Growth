/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.BCKSurfaceCutReduction
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SurfaceInterpolationWindow
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LargeDegreeHypersurfaceCover
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! A uniform large-degree surface cut and the complete projective and
affine point estimates of Binyamini–Cluckers–Kato, over each number field.
Use multiplicity threshold ceil(d/(3·64²)). The high part costs one form
of fixed degree 4·3·64². The low part costs at most Q(2Q)^4 forms of
degree d−1 in a window Q of order B^(1/10)(1+log B). -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

/-- At every height B≥2, the full projective surface is covered on its
rational height ball by O_K(B^(1/2) log(3B)^5) forms of degree d−1,
provided d>4·3·64². Even nonreduced reductions are allowed. -/
theorem variableDegreeSurface_heightCover (K : Type) [Field K] [NumberField K] :
    ∃ C≥(1:ℝ), ∀ {d : ℕ} (F : Poly K 4) (B : ℝ), 49152<d →
      F.IsHomogeneous d → F≠0 → 2≤B →
      ∃ T : Finset (Poly K 4), (T.card:ℝ)≤C*B^(1/2:ℝ)*(Real.log (3*B))^5 ∧
        (∀ G∈T,G≠0 ∧ G.IsHomogeneous (d-1)) ∧
        ∀ p∈atHeight (hypersurface F) B, ∃ G∈T, p∈hypersurface G := by
  generalize ht : (49152:ℕ)=t
  obtain ⟨A,aOne,frames⟩ := hypersurfaceIntegralFrames K 4
  obtain ⟨M,mOne,window⟩ := surface_fixedScaleInterpolationPrimes K t aOne
  let C := 1+16*M^5
  have mp := zero_lt_one.trans_le mOne
  refine ⟨C,le_add_of_nonneg_right (by positivity),?_⟩
  intro d F B beyond hom nf big
  obtain ⟨model⟩ := frames F hom nf
  obtain ⟨S,num,primes,budget⟩ := window B big
  let m := ⌈(d:ℝ)/12288⌉₊
  let L := 1+Real.log B
  let Q := M*L*B^(1/10:ℝ)
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have positive : 0<m := Nat.ceil_pos.mpr (by positivity)
  have mp' : 0<(m:ℝ) := Nat.cast_pos.mpr positive
  have threshold : (d:ℝ)≤m*12288 := (div_le_iff₀ (by norm_num : (0:ℝ)<12288)).mp (Nat.le_ceil _)
  have highFit : (2+2)*d<m*(t+1) := by
    rw [←ht]
    exact_mod_cast (show (2+2:ℝ)*d<(m:ℝ)*(49152+1) by linarith only [threshold,mp'])
  have small (μ : ℕ) (hμ : μ<m) : ((2:ℝ)+1)*μ*64^(2:ℕ)≤d := by
    have h : (μ:ℝ)*12288≤d := (le_div_iff₀ (by norm_num : (0:ℝ)<12288)).mp (Nat.lt_ceil.mp hμ).le
    linarith only [h]
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := le_add_of_nonneg_right (Real.log_nonneg bo)
  have qp : 0≤Q := by dsimp only [Q]; positivity [zero_le_one.trans lo]
  obtain ⟨T,card,forms,cover⟩ := hypersurface_residueCoverAtScale (n:=2) (t:=t) model hom (by decide)
    (by omega) aOne big (by norm_num : (1:ℝ)≤64) qp positive beyond highFit small S num
    (fun P hP ↦ by simpa only [Nat.cast_ofNat,show (2:ℝ)+2=4 by norm_num] using primes P hP) budget
  have half : (B^(1/10:ℝ))^(5:ℕ)=B^(1/2:ℝ) := by
    rw [←Real.rpow_mul_natCast bp.le]
    norm_num
  have cost : Q*(2*Q)^4=16*M^5*B^(1/2:ℝ)*L^5 := by
    rw [←half]
    dsimp only [Q]
    ring
  have logLe : L≤Real.log (3*B) := by
    rw [Real.log_mul (by norm_num) bp.ne']
    exact add_le_add ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le) le_rfl
  have root : 1≤B^(1/2:ℝ) := Real.one_le_rpow bo (by norm_num)
  have unit : 1≤B^(1/2:ℝ)*L^5 := one_le_mul_of_one_le_of_one_le root (one_le_pow₀ lo)
  refine ⟨T,card.trans ?_,forms,cover⟩
  rw [cost]
  calc
    _ ≤ B^(1/2:ℝ)*L^5+16*M^5*B^(1/2:ℝ)*L^5 := add_le_add unit le_rfl
    _ = C*B^(1/2:ℝ)*L^5 := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans lo) logLe 5)
      (mul_nonneg (by dsimp only [C]; positivity) (Real.rpow_nonneg bp.le _))

/-- Multiplication of the proper forms gives one proper cut for the
original affine chart. Its degree costs only one power of d+1. -/
theorem variableDegreeAffineSurface_cut (K : Type) [Field K] [NumberField K] :
    polynomialAffineSurfaceCut K 49152 := by
  obtain ⟨C,cOne,cover⟩ := variableDegreeSurface_heightCover K
  refine ⟨C,1,5,zero_lt_one.trans_le cOne,?_⟩
  intro d f B beyond deg top big
  let F := dilatedHomogenization f d 1 0
  have geo : geoForm d F := dilatedHomogenization_geo top one_ne_zero 0
  have nf := geo.irreducible.ne_zero
  obtain ⟨T,card,forms,covers⟩ := cover F B beyond geo.1 nf big
  let H := ∏ G∈T, G
  have form : H.IsHomogeneous (T.card*(d-1)) := by
    simpa only [H,id_eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using
      IsHomogeneous.prod T id (fun _ ↦ d-1) (fun G hG ↦ (forms G hG).2)
  have proper : ¬F∣H := by
    intro dv
    obtain ⟨G,mem,dvd⟩ := (geo.irreducible.prime.dvd_finsetProd_iff id).mp dv
    obtain ⟨ng,hg⟩ := forms G mem
    have h := (geo.1.totalDegree nf).symm.trans_le ((totalDegree_le_of_dvd_of_isDomain dvd ng).trans hg.totalDegree_le)
    omega
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have dLe : ((d-1:ℕ):ℝ)≤(d:ℝ)+1 := (Nat.cast_le.mpr (Nat.sub_le d 1)).trans (by linarith)
  refine ⟨T.card*(d-1),H,?_,form,proper,?_⟩
  · rw [Nat.cast_mul,pow_one]
    have logPos := Real.log_nonneg (show 1≤3*B by linarith)
    calc
      _ ≤ (C*B^(1/2:ℝ)*(Real.log (3*B))^5)*((d:ℝ)+1) :=
        mul_le_mul card dLe (Nat.cast_nonneg _) (by positivity [zero_le_one.trans cOne])
      _ = _ := by ring
  · intro x hx
    let p := dilationPoint (0:Vec K 3) (one_ne_zero : (1:K)≠0) x
    have on : p∈hypersurface F := (dilationPoint_mem_iff one_ne_zero geo.1).mpr <| by
      rw [show F=dilatedHomogenization f d 1 0 from rfl,dilatedHomogenization_chart f deg.le,hx.2,mul_zero]
    have height : p.mulHeight≤B := by
      change (Projectivization.mk K _ _).mulHeight≤_
      rw [Projectivization.mulHeight_mk]
      simp only [dilationVector,sub_zero,Fin.append_right_eq_snoc]
      apply height_of_integralWidth _ bo
      intro i
      cases i using Fin.lastCases with
      | last =>
        change integralWidth (Fin.snoc (α:=fun _ ↦ K) x 1 (Fin.last 3)) B
        rw [Fin.snoc_last]
        exact ⟨isIntegral_one,fun v ↦ by simpa using bo⟩
      | cast j => simpa only [Fin.snoc_castSucc] using (show integralWidth (x j) B from ⟨hx.1.1 j,hx.1.2 j⟩)
    obtain ⟨G,hG,hit⟩ := covers p ⟨on,height⟩
    have zero := (dilationPoint_mem_iff one_ne_zero (forms G hG).2).mp hit
    change eval (Fin.snoc x 1) (∏ G∈T,G)=0
    rw [map_prod]
    exact Finset.prod_eq_zero hG (by simpa only [dilationVector,sub_zero,Fin.append_right_eq_snoc] using zero)

/-- Both curve bounds and all projective hypersurface estimates of the published counting input,
with the constants quantified before the degree.

The number-field proof combines bounded projections and determinant estimates with polynomial
surface cuts obtained by residue-class interpolation. It chooses the hypersurface logarithmic
exponent for fixed `K` and `N`. Theorem 4 takes the exponent to depend only on `N`.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorems 1 and 4, Corollary
12 and equations (2), (5)–(6), (27)–(28) and (36). -/
theorem publishedCounting_proved : Claim.publishedCounting :=
  publishedCounting_of_polynomialSurfaceCuts 49152 (by decide) variableDegreeAffineSurface_cut

end DimensionGrowth
