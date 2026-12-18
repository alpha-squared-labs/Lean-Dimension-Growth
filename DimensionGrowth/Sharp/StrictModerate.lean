/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.NumberTheory.Height.MvPolynomial

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeVertexHeight
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import Mathlib.Tactic

/-! Exact endpoint. Adapted from AffineConeVertexHeight. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCut

open Module
theorem moderate (curvesIn : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    : ∃ C > (0:ℝ), ∀ (G : Poly K 3), G.IsHomogeneous 3 → Irreducible G →
      ∀ (v : Vec K 3) (B : ℝ), 2 ≤ B → Height.mulHeight (Fin.snoc v 1) ≤ B^(1/2:ℝ) →
      CardBound {x ∈ integralBox K 3 B | eval (x-v) G = 0} (C*B) := by
  classical
  obtain ⟨M,hM,many⟩ := affineCubic_repeatedGenerators_of_curves curvesIn K
  obtain ⟨D,hD,height⟩ := translatedDirection_height K 3
  have dp := zero_lt_one.trans_le hD
  obtain ⟨a,ha,curves⟩ := fixedDegreeProjectiveCurve_count K 2 3 (by decide)
  let V := a*D^(2/3:ℝ)
  have vp : 0 < V := by dsimp [V]; positivity
  refine ⟨1+M+V,by positivity,?_⟩
  intro G hom irr v B hB vertex
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  let R := D*B^(3/2:ℝ)
  have low : 2 ≤ R := hB.trans (calc
    B ≤ B^(3/2:ℝ) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le unit (by norm_num))
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hD)
  have rp : 0 < R := by linarith
  let T := atHeight (hypersurface G) R
  have dirCount : CardBound T (V*B) := by
    have curve := curves (Ideal.span {G}) (projectiveIdeal_of_irreducibleForm hom irr (by decide))
      (hypersurface_dimDegree hom irr.ne_zero (by decide)) R low
    rw [idealPoints_span_form] at curve
    refine curve.weaken (le_of_eq ?_)
    dsimp only [R,V]
    rw [Real.mul_rpow dp.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le]
    norm_num
    ring
  let line (p : Point K 3) := translateSet (K ∙ p.rep) v ∩ integralBox K 3 B
  let single (p : T) := {x ∈ line p.val | ∀ y ∈ line p.val, y = x}
  let singles := ⋃ p : T, single p
  have singlesCount : CardBound singles (V*B) := by
    have count (p : T) : CardBound (single p) 1 := by
      have sub : (single p).Subsingleton := fun _ hx _ hy ↦ hy.2 _ hx.1
      exact ⟨sub.finite,by exact_mod_cast (Set.ncard_le_one sub.finite).mpr sub⟩
    simpa only [mul_one] using cardBound_of_set_cover dirCount singles single
      (fun x hx ↦ Set.mem_iUnion.mp hx) (by norm_num : (0:ℝ) ≤ 1) count
  have central : CardBound ({v} : Set (Vec K 3)) 1 := ⟨Set.finite_singleton _,by simp⟩
  have bound := (central.union (many G hom irr v B hB)).union singlesCount
  have total : 1+M*B+V*B ≤ (1+M+V)*B := by
    linarith
  apply (bound.weaken total).subset
  intro x hx
  by_cases same : x = v
  · exact Or.inl (Or.inl same)
  let w := x-v
  have nw : w ≠ 0 := sub_ne_zero.mpr same
  let p := Projectivization.mk K w nw
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep K w nw
  change (s:K) • w = p.rep at rep
  have on : p ∈ hypersurface G := by
    change eval p.rep G = 0
    rw [← rep,hom.eval_smul,show eval w G = 0 from hx.2,mul_zero]
  have mem : x ∈ line p := by
    refine ⟨Submodule.mem_span_singleton.mpr ⟨(s:K)⁻¹,?_⟩,hx.1⟩
    rw [← rep,inv_smul_smul₀ s.ne_zero]
  by_cases ex : ∃ y ∈ line p, x ≠ y
  · exact Or.inl (Or.inr ⟨hx.1,p,on,mem.1,ex⟩)
  have ht : p ∈ T := by
    refine ⟨on,?_⟩
    rw [Projectivization.mulHeight_mk]
    calc
      _ ≤ D*B*Height.mulHeight (Fin.snoc v 1) := height v x B unit hx.1
      _ ≤ D*B*B^(1/2:ℝ) := mul_le_mul_of_nonneg_left vertex (by positivity)
      _ = _ := by dsimp only [R]; rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add bp,Real.rpow_one]; ring
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨p,ht⟩,mem,fun y hy ↦ (not_not.mp fun ne ↦ ex ⟨y,hy,ne⟩).symm⟩)

end DimensionGrowth.SharpCut
