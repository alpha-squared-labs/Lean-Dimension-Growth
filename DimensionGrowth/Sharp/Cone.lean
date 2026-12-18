/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MinWidth
public import DimensionGrowth.Sharp.Statements
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.SharpProjectiveConeBoxes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
import Mathlib.Tactic

/-! At the plane-curve endpoint use the convergent reciprocal height sum.
For larger quotients, the exact exponent is already at least two. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def Claim.sharpCurveCone : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ), 3 ≤ δ →
    ∃ C > (0:ℝ), ∀ F : Poly K 3, geoForm δ F → ∀ B ≥ (1:ℝ),
      CardBound (zeroBox F B) (C*B)

theorem Result.sharpCurveCone : Claim.sharpCurveCone := by
  classical
  intro K _ _ δ degree
  obtain ⟨h,hPos,curves⟩ := fixedDegreePlaneCurve_count K δ (by omega)
  obtain ⟨A,aPos,recips⟩ := sublinearHeight_reciprocal_sum (α := Point K 3) h hPos
  obtain ⟨c,cOne,lines⟩ := subspaceBox_height_count K 3
  have cp := zero_lt_one.trans_le cOne
  refine ⟨1+2*c*A,by positivity,?_⟩
  intro F geo B hb
  have bp := zero_lt_one.trans_le hb
  let T := (atHeight_finite (hypersurface F) B).toFinset
  have sublinear (R : ℝ) (bigR : 2≤R) : CardBound (atHeight (hypersurface F) R) (h*R^(3/4:ℝ)) := by
    apply (curves F geo R bigR).weaken
    apply mul_le_mul_of_nonneg_left _ hPos.le
    have three : (3:ℝ)≤δ := by exact_mod_cast degree
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have sum := recips Projectivization.mulHeight Projectivization.one_le_mulHeight (hypersurface F)
    sublinear T (fun p hp ↦ ((atHeight_finite _ _).mem_toFinset.mp hp).1)
  let S (p : T) := translateSet (K ∙ p.val.rep) 0 ∩ integralBox K 3 B
  have each (p : T) : CardBound (S p) ((2*c*B)*p.val.mulHeight⁻¹) := by
    have count := lines (K ∙ p.val.rep) 0 (finrank_span_singleton p.val.rep_ne_zero) 0 B hb
    rw [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] at count
    have ht := ((atHeight_finite _ _).mem_toFinset.mp p.property).2
    have q := (one_le_div p.val.mulHeight_pos).mpr ht
    apply count.weaken
    exact (mul_le_mul_of_nonneg_left (add_le_add q le_rfl) cp.le).trans_eq (by rw [div_eq_mul_inv]; ring)
  have all : CardBound (⋃ p : T,S p) (2*c*A*B) := by
    refine ⟨Set.finite_iUnion fun p ↦ (each p).1,?_⟩
    calc
      _ ≤ ∑ p : T,((S p).ncard:ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype S
      _ ≤ ∑ p : T,(2*c*B)*p.val.mulHeight⁻¹ := Finset.sum_le_sum fun p _ ↦ (each p).2
      _ = (2*c*B)*∑ p∈T,p.mulHeight⁻¹ := by
        rw [←Finset.mul_sum, Finset.sum_coe_sort T (fun p : Point K 3 ↦ p.mulHeight⁻¹)]
      _ ≤ (2*c*B)*A := mul_le_mul_of_nonneg_left sum (by positivity)
      _ = _ := by ring
  have origin : CardBound ({0} : Set (Vec K 3)) 1 := ⟨Set.finite_singleton _,by simp⟩
  refine ((origin.union all).subset ?_).weaken (by linarith)
  rintro x ⟨box,zero⟩
  by_cases hx : x=0
  · exact Or.inl hx
  let p := Projectivization.mk K x hx
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  change (a:K) • x=p.rep at rep
  have on : p∈hypersurface F := by change eval p.rep F=0; rw [←rep,geo.1.eval_smul,zero,mul_zero]
  have small : p.mulHeight≤B := by
    rw [Projectivization.mulHeight_mk]
    exact height_of_integralWidth x hb (fun i ↦ ⟨box.1 i,box.2 i⟩)
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨p,(atHeight_finite _ _).mem_toFinset.mpr ⟨on,small⟩⟩,?_,box⟩)
  change x-0∈K ∙ p.rep
  rw [sub_zero]
  exact Submodule.mem_span_singleton.mpr ⟨(a:K)⁻¹,by rw [←rep,inv_smul_smul₀ a.ne_zero]⟩

theorem sharpConeSquares (K : Type) [Field K] [NumberField K] (m δ : ℕ) (hm : 3 ≤ m)
    (degree : 3 ≤ δ) (base : 4 ≤ m → sharpHypersurfaceAt K (m-2) δ) :
    ∃ c > (0:ℝ), ∀ G : Poly K m, geoForm δ G → SharpBox.squares {x | eval x G = 0} c := by
  have common : ∃ c > (0:ℝ), ∀ F : Poly K m, geoForm δ F → ∀ B ≥ (1:ℝ),
      CardBound (zeroBox F B) (c*B^(m-2)) := by
    by_cases four : 4 ≤ m
    · obtain ⟨a,ha,proj⟩ := base four
      rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at proj
      obtain ⟨c,hc,bound⟩ := sharpConeBox_of_projectiveCount K m ((m-2:ℕ):ℝ) a
        (by exact_mod_cast (show 2 ≤ m-2 by omega)) ha
      refine ⟨c,hc,fun F geo B hb ↦ ?_⟩
      simpa only [Real.rpow_natCast] using bound F δ geo.1
        (fun R hr ↦ by simpa only [Real.rpow_natCast] using proj F geo R hr) B hb
    · have : m = 3 := by omega
      subst m
      simpa using Result.sharpCurveCone K δ degree
  obtain ⟨c,hc,cone⟩ := common
  refine ⟨c,hc,?_⟩
  intro G geo e B hB
  let F := linearPullback e.symm.toLinearMap G
  have values (x) : eval x F = eval (e.symm x) G := eval_linearPullback _ x G
  have geoF : geoForm δ F := surjectiveQuotient_geoForm e.toLinearMap e.surjective geo
    (fun x ↦ by simpa only [LinearEquiv.coe_toLinearMap,e.symm_apply_apply] using (values (e x)).symm)
  refine (cone F geoF B hB).subset ?_
  rintro _ ⟨⟨x,(hx : eval x G = 0),rfl⟩,box⟩
  exact ⟨box,(values (e x)).trans (by rwa [e.symm_apply_apply])⟩

end DimensionGrowth
