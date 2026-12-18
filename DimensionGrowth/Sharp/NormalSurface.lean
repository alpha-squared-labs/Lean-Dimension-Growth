/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicFamilyCut
public import DimensionGrowth.Sharp.NormalCertificate
public import DimensionGrowth.Sharp.CubicGood
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldGoodSection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface
import Mathlib.Tactic

/-! A normal cubic surface of full effective rank has only finitely many
lines. Its remaining conics are bounded by their residual pencils. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpConic SharpCaps SharpNormal

theorem regularConicBound (K : Type) [Field K] [NumberField K] :
    ∃ A > (0:ℝ), ∀ F : Poly K 4, geoForm 3 F → ¬ruled (geometric F) → familyBound F (3/4) A := by
  obtain ⟨c,hc,_,num⟩ := residualConics K (1/12) (by norm_num)
  refine ⟨c*2^(3/4:ℝ),by positivity,?_⟩
  intro F geo nr R hr
  have rp := zero_lt_one.trans_le hr
  have hit := num F geo nr (2*R) (by linarith)
  refine (hit.subset ?_).weaken ?_
  · rintro V ⟨smooth,inside,Ψ,form,le⟩
    exact ⟨smooth,inside,Ψ,form,by linarith⟩
  · rw [show (2/3+1/12:ℝ)=3/4 by norm_num,Real.mul_rpow (by norm_num) rp.le,mul_assoc]

def Claim.cubicRegularSurface : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 3 F → regular (geometric F) →
      ∀ B L : ℝ, 2 ≤ B → 0 < L → ∀ S ⊆ atHeight (hypersurface F) B,
      cap F S 2 (cubeCap L) → CardBound S (C*(B^(7/4:ℝ)+L^3))

set_option maxHeartbeats 600000 in
theorem Result.cubicRegularSurface : Claim.cubicRegularSurface := by
  intro K _ _
  obtain ⟨H,hh,all⟩ := nonruledRationalSurfaceLines_count
  obtain ⟨A,ha,family⟩ := regularConicBound K
  obtain ⟨C,hc,cut⟩ := sharpSurfaceFamilyCut K (3/4) A (1/100) (by norm_num) ha (by norm_num)
  have slope : 3 ≤ (87/100:ℝ)*(2*((↑(3:ℕ):ℝ)^(1/2:ℝ))) := by
    rw [←Real.sqrt_eq_rpow]
    have h : (1732/1000:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    push_cast
    linarith
  obtain ⟨M,hm,cover⟩ := SharpSurface.curveCover K 3 le_rfl _ slope
  let D := (M+1)^2
  have dp : 0 < D := by unfold D; positivity
  have one : 1 ≤ D := one_le_pow₀ (by linarith)
  refine ⟨(3+C)*(3*D)+H,by positivity,?_⟩
  intro F geo reg B L hb hl S sub cl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have nr : ¬ruled (geometric F) := fun ruled ↦ (ruledSurfaceGeometry (Alg K) _
    (geo.1.map _) geo.2 (affineDim_le_of_dimAtMost (d:=1) reg.2) ruled).not_ge reg.1
  obtain ⟨Z,total⟩ := cover F geo B hb
  let u := (∑ i, Z.degree i)+1
  obtain ⟨T,inc,_,off⟩ := cut 3 F (by decide) geo (family F geo nr) B hb Z u (by unfold u; omega)
    (by unfold u; omega)
  have card : (T.card:ℝ) ≤ H := by simpa only [Set.ncard_coe_finset] using ((all K F geo nr).subset inc).2
  have lines := sumCover T (fun W ↦ S ∩ linearPoints W) (fun _ ↦ L^3) (by
    intro W hw
    obtain ⟨dim,van⟩ := inc hw
    have bd := cl W dim van
    rwa [cubeCap,Real.sq_sqrt (by positivity)] at bd)
  rw [Finset.sum_const,nsmul_eq_mul] at lines
  have upper : (u:ℝ) ≤ (M+1)*B^(87/100:ℝ) := by
    unfold u
    push_cast
    linarith only [total,Real.one_le_rpow bo (by norm_num : (0:ℝ) ≤ 87/100)]
  have sq : (u:ℝ)^2 ≤ D*B^(174/100:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) upper 2).trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast bp.le]; norm_num [D]
  have third : B*(u:ℝ)^(1-1/(4*(3/4)):ℝ) ≤ D*B^(174/100:ℝ) := calc
    _ ≤ B*((M+1)*B^(87/100:ℝ))^(2/3:ℝ) := by
      rw [show (1-1/(4*(3/4)):ℝ)=2/3 by norm_num]
      gcongr
    _ = (M+1)^(2/3:ℝ)*B^(1+87/100*(2/3):ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul bp.le,Real.rpow_add bp,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul ((Real.rpow_le_self_of_one_le (by linarith : 1 ≤ M+1) (by norm_num)).trans
      (le_self_pow₀ (by linarith) (by decide))) (Real.rpow_le_rpow_of_exponent_le bo (by norm_num))
      (by positivity) dp.le
  have second : B^(4/3:ℝ) ≤ D*B^(174/100:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (4/3:ℝ) ≤ 174/100)).trans
      (le_mul_of_one_le_left (by positivity) one)
  have cost : CardBound {p ∈ atHeight (hypersurface F) B | ∀ W ∈ T, p ∉ linearPoints W}
      ((3+C)*(3*D)*B^(7/4:ℝ)) := by
    push_cast at off
    refine off.weaken ?_
    calc
      _ ≤ (3+C)*B^(1/100:ℝ)*(3*(D*B^(174/100:ℝ))) := mul_le_mul_of_nonneg_left
        (by linarith only [sq,second,third]) (by positivity)
      _ = _ := by rw [show (7/4:ℝ)=1/100+174/100 by norm_num,Real.rpow_add bp]; ring
  refine ((cost.union lines).subset ?_).weaken ?_
  · intro x hx
    by_cases h : ∃ W ∈ T, x ∈ linearPoints W
    · obtain ⟨W,hw,mem⟩ := h
      exact Or.inr ⟨W,hw,hx,mem⟩
    · exact Or.inl ⟨sub hx,fun W hw mem ↦ h ⟨W,hw,mem⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ L^3),
      show 0 ≤ H*B^(7/4:ℝ) by positivity, show 0 ≤ (3+C)*(3*D)*L^3 by positivity]

end DimensionGrowth
