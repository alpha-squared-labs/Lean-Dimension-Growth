/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Tactic

/-! Specialize the determinant cover without an epsilon at e=2. Adapt the
log absorption from FixedDegreeProjectiveCurves and the large-degree
summation from SurfaceCurveCover to a total degree of order B^(σ). -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.SharpSurface

theorem cost (δ : ℕ) (degree : 3 ≤ δ) (σ : ℝ) (slope : 3 ≤ σ*(2*((δ:ℝ)^(1/2:ℝ)))) :
    ∃ D > (0:ℝ), ∀ T h : ℝ, 2 ≤ T → 1 ≤ h →
      projectiveCoverCost 2 δ T h ≤ D*T^(σ:ℝ) := by
  let r := (δ:ℝ)^(1/2:ℝ)
  let a := ((2:ℝ)+1)/(2*r)
  let b := 1/(2*(δ:ℝ)*r)
  have pos : (0:ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have rp : 0 < r := by dsimp [r]; positivity
  have le : a ≤ σ := (div_le_iff₀ (by positivity)).mpr (by norm_num; exact slope)
  have pa : 0 < a := by dsimp [a]; positivity
  have pb : 0 < b := by dsimp [b]; positivity
  have logTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨(1+Real.log 2+1/a)+(1+Real.log 2+1/b),by positivity,?_⟩
  intro T h hT hh
  have Tpos : 0 < T := by linarith
  have hpos : 0 < h := by linarith
  have growth := Real.one_le_rpow (by linarith : 1 ≤ T) pa.le
  have decay := Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr pb.le)
  have logHeight : h^(-b)*Real.log h ≤ 1/b := by
    calc
      _ ≤ h^(-b)*(h^b/b) := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hpos.le pb)
        (Real.rpow_nonneg hpos.le _)
      _ = _ := by rw [←mul_div_assoc,←Real.rpow_add hpos,neg_add_cancel,Real.rpow_zero]
  have logFactor : h^(-b)*(1+Real.log (2*h)) ≤ 1+Real.log 2+1/b := by
    rw [Real.log_mul (by norm_num) hpos.ne']
    have hconst := mul_le_mul_of_nonneg_right decay (by linarith : 0 ≤ 1+Real.log 2)
    linarith only [hconst,logHeight]
  have logT : 1+Real.log (2*T) ≤ (1+Real.log 2+1/a)*T^a := by
    rw [Real.log_mul (by norm_num) Tpos.ne']
    have hconst := le_mul_of_one_le_right (by linarith : 0 ≤ 1+Real.log 2) growth
    have bound := Real.log_le_rpow_div Tpos.le pa
    calc _ = (1+Real.log 2)+Real.log T := by ring
         _ ≤ (1+Real.log 2)*T^a+T^a/a := add_le_add hconst bound
         _ = _ := by ring
  have combine := add_le_add logT (mul_le_mul_of_nonneg_left logFactor (Real.rpow_nonneg Tpos.le a))
  simp only [projectiveCoverCost,Nat.cast_ofNat,neg_div]
  change 1+Real.log (2*T)+T^a*h^(-b)*(1+Real.log (2*h)) ≤ _
  calc
    _ ≤ (1+Real.log 2+1/a)*T^a+T^a*(1+Real.log 2+1/b) := by simpa only [mul_assoc] using combine
    _ = ((1+Real.log 2+1/a)+(1+Real.log 2+1/b))*T^a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) le) (by positivity)

theorem curveCover (K : Type) [Field K] [NumberField K] (δ : ℕ) (degree : 3 ≤ δ) (σ : ℝ) (slope : 3 ≤ σ*(2*((δ:ℝ)^(1/2:ℝ)))) :
    ∃ M > (0:ℝ), ∀ (F : Poly K 4), geoForm δ F → ∀ B ≥ (2:ℝ),
      ∃ Z : SurfaceCurveCover F B, (∑ i, (Z.degree i : ℝ)) ≤ M*B^(σ:ℝ) := by
  obtain ⟨E,cover⟩ : projectiveCoverAt K 2 δ := publishedCover.1 K 2 δ (by decide) (by omega)
  obtain ⟨D,hD,costBd⟩ := cost δ degree σ slope
  let A := max 1 E
  have ha := zero_lt_one.trans_le (le_max_left (1:ℝ) E)
  have dp : (0:ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  refine ⟨δ*(A*D),by dsimp [A]; positivity,?_⟩
  intro F geo B big
  obtain ⟨m,G,size,hom,proper,hit⟩ := cover F B geo big
  have mBound : (m:ℝ) ≤ A*D*B^(σ:ℝ) := size.trans (by
    rw [mul_assoc]
    exact mul_le_mul (le_max_right ..) (costBd _ _ big (Height.one_le_mulHeight _))
      (zero_le_one.trans (projectiveCoverCost_one_le _ _ big (Height.one_le_mulHeight _))) ha.le)
  obtain ⟨n,I,d,budget,prime,positive,dim,contains,points⟩ :=
    surfaceSection_curveFamily geo (by omega) hom proper
  let Z : SurfaceCurveCover F B := ⟨n,I,d,prime,positive,dim,contains,
    fun p hp ↦ points p.rep p.rep_ne_zero hp.1 (hit hp)⟩
  refine ⟨Z,?_⟩
  calc
    (∑ i, (d i:ℝ)) ≤ (m:ℝ)*δ := by exact_mod_cast budget
    _ ≤ _ := (mul_le_mul_of_nonneg_right mBound dp.le).trans_eq (by ring)

theorem higherCurves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M) (σ : ℝ) (upper : σ ≤ 87/100) : ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 4) (T : ℝ), 2 ≤ T →
      ∀ Z : SurfaceCurveCover F T, (∑ i, (Z.degree i : ℝ)) ≤ M*T^(σ:ℝ) →
      CardBound (atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T)
        (C*T^(σ+1:ℝ)) := by
  classical
  obtain ⟨a,ha,curves⟩ := curveBounds K 3 (by decide)
  obtain ⟨L, hL, logs⟩ := logPower_height_bound 12 (by norm_num : (0:ℝ) < 1/256)
  let A := a*L*(128+M)
  have pA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*M, mul_pos pA hM, ?_⟩
  intro F T hT Z budget
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  let members (i : Fin Z.size) := atHeight {q ∈ idealPoints (Z.curve i) | 3 ≤ Z.degree i} T
  have per (i) : CardBound (members i) ((A*T^(9/10:ℝ))*(Z.degree i)) := by
    let δ : ℝ := Z.degree i
    by_cases hd : 3 ≤ Z.degree i
    · have three : (3:ℝ) ≤ δ := by dsimp [δ]; exact_mod_cast hd
      have pδ : 0 < δ := by linarith
      have base := (curves (Z.curve i) (Z.degree i) T (Z.prime i) (Z.dimDegree i) hT) (by omega)
      have logBound := logs T hT
      have reduced : CardBound (members i) (a*L*δ*(δ*T^(2/δ+1/256))) := by
        refine (base.subset (show members i ⊆ atHeight (idealPoints (Z.curve i)) T from
          fun _ h ↦ ⟨h.1.1,h.2⟩)).weaken ?_
        calc
          _ ≤ a*δ^2*T^(2/δ)*(L*T^(1/256:ℝ)) := mul_le_mul_of_nonneg_left logBound (by positivity)
          _ = _ := by rw [Real.rpow_add pt]; ring
      have exponent : δ*T^(2/δ+1/256) ≤ (128+M)*T^(9/10:ℝ) := by
        by_cases big : 128 ≤ δ
        · have den : 2/δ ≤ 1/64 := (div_le_iff₀ pδ).mpr (by linarith)
          have d := (Finset.single_le_sum (fun t _ ↦ Nat.cast_nonneg (Z.degree t)) (Finset.mem_univ i)).trans budget
          calc
            _ ≤ (M*T^(σ:ℝ))*T^(1/64+1/256:ℝ) := mul_le_mul d
              (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity) (by positivity)
            _ = M*T^(σ+(1/64+1/256):ℝ) := by rw [Real.rpow_add pt (σ)]; ring
            _ ≤ _ := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
              (by positivity) (by positivity)
        · have den : 2/δ ≤ 2/3 := (div_le_iff₀ pδ).mpr (by linarith)
          exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity) (by positivity)
      exact reduced.weaken ((mul_le_mul_of_nonneg_left exponent (by positivity : 0 ≤ a*L*δ)).trans_eq
        (by change _ = (A*T^(9/10:ℝ))*δ; dsimp [A]; ring))
    · have empty : members i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hd h.1.2)
      rw [empty]; exact ⟨Set.finite_empty, by simp; positivity⟩
  let S := atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T
  have sub : S ⊆ ⋃ i, members i := by
    rintro q ⟨⟨i,hd,hq⟩,ht⟩; exact Set.mem_iUnion.mpr ⟨i,⟨hq,hd⟩,ht⟩
  have finite := Set.finite_iUnion (fun i ↦ (per i).1)
  refine ⟨finite.subset sub, ?_⟩
  calc
    (S.ncard:ℝ) ≤ ∑ i, ((members i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype members)
    _ ≤ ∑ i, (A*T^(9/10:ℝ))*(Z.degree i) := Finset.sum_le_sum fun i _ ↦ (per i).2
    _ ≤ (A*T^(9/10:ℝ))*(M*T^(σ:ℝ)) := by rw [← Finset.mul_sum]; gcongr
    _ = (A*M)*T^(9/10+σ:ℝ) := by rw [Real.rpow_add pt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity)

end DimensionGrowth.SharpSurface
