/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputHeightAlternatives
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The original height budget in the one-square branch for all
three transverse ranks. Only rank three uses the bound for H. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def nonzeroSquareOutput {k : Type} [Field k] {n : ℕ} (F : Poly k n) (S H : Submodule k (Vec k n)) : Prop :=
  ∃ p ∈ H, ∃ f : Vec k n →ₗ[k] k, f p=1 ∧
    (∀ s∈S, ∀ x∈H, eval x (polar F s)=(f x)^2*eval p (polar F s)) ∧ ∃ s∈S, eval p (polar F s)≠0

theorem squareOutput_heightBudget {c t a s h v e B : ℝ} {R : ℕ} (hc : 1 ≤ c) (ht : 0 < t)
    (ha : 0 < a) (hs : 0 < s) (hh : 1 ≤ h) (hv : 0 < v) (he : 0 < e) (hb : 1 ≤ B)
    (low : t ≤ B^(19/25:ℝ)) (rlo : 3 ≤ R) (rhi : R ≤ 5) (long : B^2 ≤ c*a)
    (upper : R=3 → h ≤ c*B^(26/25:ℝ)) (det : a*h^((R:ℝ)/2) ≤ c*t^((R:ℝ)/2)*s)
    (primary : e*v^2 ≤ c*t*s*h^2)
    (secondary : s^3 ≤ c*t*v^3 ∨ s^2 ≤ c*t*h*v) : e ≤ c^10*B^2 := by
  have cp := zero_lt_one.trans_le hc
  have hp := zero_lt_one.trans_le hh
  have bp := zero_lt_one.trans_le hb
  have hc0 := Real.log_nonneg hc
  have hh0 := Real.log_nonneg hh
  have hb0 := Real.log_nonneg hb
  have T := Real.log_le_log ht low
  rw [Real.log_rpow bp] at T
  have A := Real.log_le_log (pow_pos bp 2) long
  rw [Real.log_pow,Real.log_mul cp.ne' ha.ne'] at A
  have H (r : R=3) := Real.log_le_log hp (upper r)
  simp only [Real.log_mul cp.ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_rpow bp] at H
  have D := Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hp _)) det
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp,
    Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos ht _)).ne' hs.ne',
    Real.log_mul cp.ne' (Real.rpow_pos_of_pos ht _).ne',Real.log_rpow ht] at D
  have P := Real.log_le_log (mul_pos he (pow_pos hv 2)) primary
  rw [Real.log_mul he.ne' (pow_pos hv _).ne',Real.log_pow,Real.log_mul (mul_pos (mul_pos cp ht) hs).ne' (pow_pos hp _).ne',
    Real.log_pow,Real.log_mul (mul_pos cp ht).ne' hs.ne',Real.log_mul cp.ne' ht.ne'] at P
  apply (Real.log_le_log_iff he (mul_pos (pow_pos cp _) (pow_pos bp _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (pow_pos bp _).ne',Real.log_pow,Real.log_pow]
  rcases secondary with q | q
  · have Q := Real.log_le_log (pow_pos hs 3) q
    rw [Real.log_pow,Real.log_mul (mul_pos cp ht).ne' (pow_pos hv _).ne',
      Real.log_pow,Real.log_mul cp.ne' ht.ne'] at Q
    interval_cases R <;> norm_num at D A P Q ⊢
    · linarith [H rfl]
    · linarith
    · linarith
  · have Q := Real.log_le_log (pow_pos hs 2) q
    rw [Real.log_pow,Real.log_mul (mul_pos (mul_pos cp ht) hp).ne' hv.ne',
      Real.log_mul (mul_pos cp ht).ne' hp.ne',Real.log_mul cp.ne' ht.ne'] at Q
    interval_cases R <;> norm_num at D A P Q ⊢ <;> linarith

/-- Projective counting may use the linear alternative, the ordinary
small radical, or the actual invariant section vertex. The constants
are fixed before the cubic, hyperplane, and original box. -/
theorem squareOutput_heightAlternative (hessianBound : Claim.eightVariableHessian)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      geoForm 3 F → effective F=8 → singularCodim F 3 → 2 ≤ B → shortFree F B → coeffHeight F ≤ B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3=n → 3 ≤ R →
      nonzeroSquareOutput (geometric F) S (baseSpace H) →
      spanCase F 4 ∨ (∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ B^2 ∧ finrank K U+8-n ∈ [1,2]) ∨
      (finrank K (sectionVertexSpace F H)+4=n ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^((finrank K (sectionVertexSpace F H):ℝ)/3)) := by
  obtain ⟨p,_,transverse⟩ := geometricTransverse_overClosure K n
  obtain ⟨q,_,heights⟩ := squareOutput_originalHeightAlternatives K n
  obtain ⟨l,_,vertexLower⟩ := shortFree_vertexHeight K n
  obtain ⟨h,hbound⟩ := hessianBound K n 1 hn le_rfl
  let c := max (max 1 p) (max q (max l h))
  have hc : 1 ≤ c := (le_max_left 1 p).trans (le_max_left ..)
  have pcap : p ≤ c := (le_max_right ..).trans (le_max_left ..)
  have qcap : q ≤ c := (le_max_left ..).trans (le_max_right ..)
  have lcap : l ≤ c := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hcap : h ≤ c := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨c^10,one_le_pow₀ hc,?_⟩
  rintro F B H A S R geo eff cod big free low flag size rlo ⟨p₀,ph,f,fp,square,active⟩
  by_cases lin : spanCase F 4
  · exact Or.inl lin
  right
  let U := planeFieldPoints K A
  let S₀ := planeFieldPoints K S
  let T₀ := planeFieldPoints K (baseSpace H ⊓ f.ker)
  let E := sectionVertexSpace F H
  have width : finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) := by have := flag.2.2.1; omega
  have intrinsic := squareOutput_reducedSingularSpan geo.1 cod flag width f p₀ ph fp square active
  obtain ⟨ds,da⟩ := intrinsicNormalFlag_descends geo.1 flag intrinsic
  change baseSpace S₀=S at ds
  change baseSpace U=A at da
  obtain ⟨_,dim⟩ := squareOutput_originalVertex geo.1 intrinsic f p₀ ph square active
  change finrank K E+1=finrank (Alg K) S at dim
  have radRank : finrank K U+R=finrank (Alg K) S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag
    rwa [←da,baseSpace_finrank] at d
  have kv := (normalFlag_descendedRadical geo.1 cod U (da.symm ▸ flag) size).1
  have mono := Submodule.finrank_mono kv
  have full : effective F+finrank K (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
    exact (vertex_kernel_rank F).2
  have rhi : R ≤ 5 := by omega
  by_cases small : R ≤ 4 ∧ planeHeight U ≤ B^2
  · exact Or.inl ⟨U,da.symm,small.2,by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega⟩
  right
  have hb : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le hb
  have jF : 0 < coeffHeight F := Height.mulHeight_pos _
  have jU : 0 < planeHeight U := Height.mulHeight_pos _
  have jS : 0 < planeHeight S₀ := Height.mulHeight_pos _
  have jH : 0 < planeHeight H := Height.mulHeight_pos _
  have jT : 0 < planeHeight T₀ := Height.mulHeight_pos _
  have aLower : B^2 ≤ c*planeHeight U := by
    by_cases r : R ≤ 4
    · exact (le_of_not_ge fun hU ↦ small ⟨r,hU⟩).trans (le_mul_of_one_le_left jU.le hc)
    · have eq := Submodule.eq_of_le_of_finrank_eq kv (by omega)
      have bound := vertexLower F 1 B le_rfl bp.le (by simpa only [one_mul] using free)
      rw [eff,eq] at bound
      exact ((pow_le_pow_right₀ hb (show 2 ≤ n-8 by omega)).trans bound).trans (mul_le_mul_of_nonneg_right lcap jU.le)
  have hUpper (r : R=3) : planeHeight H≤c*B^(26/25:ℝ) := by
    obtain ⟨direction,member,nonzero⟩ := active
    have b := hbound F B H A S R eff geo cod big (by simpa only [one_mul] using free)
      (by simpa only [one_mul] using low) flag size ⟨direction,member,p₀,ph,nonzero⟩ (Or.inl r)
    exact ((b.resolve_left lin).2).trans (mul_le_mul_of_nonneg_right hcap (Real.rpow_nonneg bp.le _))
  have det := transverse F A S (baseSpace H) R geo.1 geo.irreducible.ne_zero flag
  rw [←da,←ds,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at det
  obtain ⟨main,alt⟩ := heights F A S H R f p₀ geo.1 cod flag width ph fp square active
  change planeHeight E*planeHeight T₀^2≤q*coeffHeight F*planeHeight S₀*planeHeight H^2 at main
  change planeHeight S₀^3≤q*coeffHeight F*planeHeight T₀^3 ∨ planeHeight S₀^2≤q*coeffHeight F*planeHeight H*planeHeight T₀ at alt
  have result := squareOutput_heightBudget hc jF jU jS (show 1 ≤ planeHeight H from Height.one_le_mulHeight _) jT
    (show 0 < planeHeight E from Height.mulHeight_pos _) hb low rlo rhi aLower hUpper
    (det.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pcap (Real.rpow_nonneg jF.le _)) jS.le))
    (main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qcap jF.le) jS.le)
      (sq_nonneg _))) (alt.imp (fun z ↦ z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qcap jF.le)
      (pow_nonneg jT.le 3))) (fun z ↦ z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right qcap jF.le) jH.le) jT.le)))
  have six : (6:ℝ) ≤ finrank K E := by exact_mod_cast (show 6 ≤ finrank K E by omega)
  exact ⟨by change finrank K E+4=n; omega,result.trans (mul_le_mul_of_nonneg_left ((Real.rpow_ofNat ..).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith : (2:ℝ) ≤ (finrank K E:ℝ)/3))) (pow_nonneg (zero_le_one.trans hc) _))⟩

end DimensionGrowth
