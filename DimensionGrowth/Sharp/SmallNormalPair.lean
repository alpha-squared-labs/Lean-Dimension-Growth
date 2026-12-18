/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CubicFivefold
public import DimensionGrowth.Sharp.ShortNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Tactic

/-! Points with a small first normal among the exceptional two-normal sections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SharpSections
open SharpQuartic
theorem shortRay {K : Type} [Field K] [NumberField K] {n r : ℕ} (hr : 1 ≤ r)
    (U : Submodule K (Vec K n)) (rank : finrank K U = r) :
    ∃ V : Submodule K (Vec K n), finrank K V = 1 ∧ planeHeight V ≤ 2*relMinimum U 1 ∧ V ≤ U := by
  obtain ⟨v,li,span,box⟩ := frame_of_minimumWidths U rank
    (fun i ↦ 2*relMinimum U (i.val+1)) (fun _ ↦ le_rfl)
  let i : Fin r := ⟨0,hr⟩
  let x := v i
  have mem : x ∈ U := span ▸ Submodule.subset_span (Set.mem_range_self i)
  let p := Projectivization.mk K x (li.ne_zero i)
  obtain ⟨a,e⟩ := Projectivization.exists_smul_eq_mk_rep K x (li.ne_zero i)
  change (a:K) • x = p.rep at e
  refine ⟨K ∙ p.rep,finrank_span_singleton p.rep_ne_zero,?_,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by rw [←e]; exact U.smul_mem _ mem))⟩
  rw [planeHeight_pointSpan,Projectivization.mulHeight_mk]
  have le := relMinimum_one_le U le_rfl (hr.trans_eq rank.symm)
  exact height_of_integralWidth x (by linarith) (fun j ↦ ⟨(box i).1 j,(box i).2 j⟩)


theorem smallPairPoints (K : Type) [Field K] [NumberField K] {A : ℝ} (ha : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ F : Poly K 8, geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F →
    ∀ B ≥ (2:ℝ), CardBound {p ∈ atHeight (hypersurface F) B | ∃ U : Submodule K (Vec K 8),
      finrank K U = 6 ∧ p.rep ∈ U ∧ relMinimum (coordinateAnnihilator U) 1 ≤ (A*B^(2/7:ℝ))^(1/10:ℝ)}
      (C*B^6) := by
  obtain ⟨g,hg,planes⟩ := normalCubic_codimTwoPointCount K 5
  obtain ⟨m,hm,piece⟩ := properSection K 7 5 (by decide) 3 (by decide) (by decide) (1/5)
    (by norm_num) (weakSectionEstimate K 7 5 (by decide))
  obtain ⟨v,hv,count⟩ := Result.sharpFrameCount K 8 7
  let W := 2*A^(1/10:ℝ)
  have wo : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow ha (by norm_num))
  refine ⟨g+v*W^8*m,by positivity,?_⟩
  intro F geo normal eff B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨s,hs,hcod⟩ := cubic_singularCodim_exists geo
  have nc : s ≠ 1 := fun eq ↦ normal (eq ▸ hcod)
  obtain ⟨j,dim,eq⟩ := hcod
  have sing : dimAtMost (singularCone (geometric F)) 5 := Or.inr ⟨j,dim,by omega⟩
  have rank : 4 ≤ effective (geometric F) := by rw [geometric,effective_baseChange]; omega
  have low := planes _ (geo.1.map _) geo.2 rank sing B bo
  let R := W*B^(1/35:ℝ)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le wo (Real.one_le_rpow bo (by norm_num))
  let T := {U : Submodule K (Vec K 8) | finrank K U = 7 ∧ planeHeight U ≤ R}
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats 5 F B) B
  have parts := cardBound_of_set_cover (count R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ m*B^(((5:ℕ):ℝ)+1/5))
    (fun i ↦ piece F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hb)
  have paid : v*R^8*(m*B^(((5:ℕ):ℝ)+1/5)) ≤ v*W^8*m*B^6 := by
    have le : (B^(1/35:ℝ))^8 * B^(((5:ℕ):ℝ)+1/5) ≤ B^6 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp,←Real.rpow_ofNat B 6]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    exact le_trans (le_of_eq (by dsimp only [R];ring)) (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ v*W^8*m))
  rw [add_mul]
  apply (low.union (parts.weaken paid)).subset
  rintro p ⟨h,U,dimU,on,short⟩
  by_cases ok : p ∈ offFlats 5 F B
  · obtain ⟨Y,one,ht,sub⟩ := shortRay (r:=2) (by decide) (coordinateAnnihilator U)
      (by have := coordinateAnnihilator_rank U; omega)
    have he : planeHeight (coordinateAnnihilator Y) ≤ R := by
      rw [coordinateAnnihilator_height]
      refine (ht.trans (mul_le_mul_of_nonneg_left short (by norm_num))).trans_eq ?_
      rw [Real.mul_rpow (zero_le_one.trans ha) (by positivity),←Real.rpow_mul bp.le,
        show (2/7:ℝ)*(1/10)=1/35 by norm_num,←mul_assoc]
    have rk : finrank K (coordinateAnnihilator Y) = 7 := by have := coordinateAnnihilator_rank Y; omega
    have inside : p.rep ∈ coordinateAnnihilator Y := by
      refine (mem_coordinateAnnihilator Y _).mpr ?_
      exact fun y hy ↦ (dotProduct_comm ..).trans ((mem_coordinateAnnihilator U y).mp (sub hy) _ on)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨_,rk,he⟩,⟨⟨h.1,inside⟩,ok⟩,h.2⟩)
  · unfold offFlats at ok
    simp only [Set.mem_ofPred_eq] at ok
    push Not at ok
    obtain ⟨V,rv,van,_,mem⟩ := ok
    exact Or.inl ⟨⟨baseSpace V,⟨(baseSpace_finrank V).trans rv,baseSpace_vanishesOn V F van⟩,
      Submodule.subset_span ⟨_,mem,rfl⟩⟩,h.2⟩

end DimensionGrowth.SharpSections
