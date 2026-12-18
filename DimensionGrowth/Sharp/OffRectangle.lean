/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularPivot

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
public import DimensionGrowth.Sharp.OpenCone
public import DimensionGrowth.Sharp.TruncatedCone
public import DimensionGrowth.Sharp.SecondMinimum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
import Mathlib.Tactic

/-! Exact endpoint. Adapted from RectangularCone. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven


variable {K : Type} [Field K] [NumberField K] {u : ℕ}

def offFamily (K : Type) [Field K] (u : ℕ) : Set (Set (Vec K (u+2))) :=
  {S | ∃ G : Poly (Alg K) (u+2), G.IsHomogeneous 3 ∧ (∃ x, eval x G ≠ 0) ∧ S = cone K u G}

theorem offSquare (hu : 2 ≤ u) (cub : ∀ η > (0:ℝ), varietyEstimate K (u+1) 3 (· = u) η)
    (η : ℝ) (pos : 0 < η) :
    ∃ C : ℝ, ∀ S ∈ offFamily K u, ∀ (e : Vec K (u+2) ≃ₗ[K] Vec K (u+2)) (T : ℝ), 1 ≤ T →
      CardBound (e '' S ∩ integralBox K (u+2) T) (C*T^((u:ℝ)+η)) := by
  obtain ⟨a,ha,points⟩ := sectionOffLinearComponents_height_count K u η pos
    (cubicSection_componentEstimates pos (cub η pos))
  obtain ⟨d,hd,count⟩ := truncatedConeBox K (u+2) u hu
  refine ⟨d*((a+1)*2^η),?_⟩
  rintro _ ⟨F,hom,⟨x,hx⟩,rfl⟩ e T one
  have tp := zero_lt_one.trans_le one
  let L := liftMap e.symm.toLinearMap
  let G := linearPullback L F
  have top : L.range = ⊤ := LinearMap.range_eq_top.mpr (geometricQuotient_surjective _
    e.symm.surjective)
  obtain ⟨y,hy⟩ : x ∈ L.range := top.symm ▸ Submodule.mem_top
  have proper : ∃ z ∈ (⊤ : Submodule (Alg K) (Vec (Alg K) (u+2))), eval z G ≠ 0 :=
    ⟨y,Submodule.mem_top,by rw [show G = _ from rfl,eval_linearPullback,hy]; exact hx⟩
  have gh := homogeneous_linearPullback L hom
  have unit : 1 ≤ (a+1)*(2*T)^η := one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (by linarith) pos.le)
  have sq := count _ unit (sectionOffLinearComponents K G ⊤ u) (e '' cone K u F)
    (by rintro _ ⟨z,hz,rfl⟩ nz; exact off_point gh (off_equiv e hz nz) nz) T one (by
      intro R lo hi
      apply (points G ⊤ gh (by rw [finrank_top,finrank_fin_fun]) proper R lo).weaken
      rw [Real.rpow_add (by linarith : 0 < R),Real.rpow_natCast,mul_comm (R^u),← mul_assoc]
      gcongr; linarith)
  apply sq.weaken
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) tp.le,Real.rpow_add tp,Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem offRectangle (hu : 2 ≤ u) (cub : ∀ η > (0:ℝ), varietyEstimate K (u+1) 3 (· = u) η)
    (η : ℝ) (pos : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ S ∈ offFamily K u, ∀ X ≥ (2:ℝ), ∀ T ≥ (1:ℝ), T ≤ X →
      CardBound (S ∩ rectBox (secondBox (u+2) X (X/T))) (C*X^η*(X/T)^u*T) := by
  obtain ⟨c,bound⟩ := rectangularCone_of_commonWidths K (u+2) (offFamily K u) u 1
    (by positivity) zero_lt_one (by
      rintro _ ⟨G,hom,_,rfl⟩ s x hx nz
      exact off_smul hom (hx (right_ne_zero_of_smul nz)) (left_ne_zero_of_smul nz))
      (offSquare hu cub) η pos
  refine ⟨max c 1,le_max_right ..,?_⟩
  intro S hS X hX T hT le
  have tp := zero_lt_one.trans_le hT
  have xp := tp.trans_le le
  have o := (one_le_div tp).mpr le
  have sm := div_le_self xp.le hT
  let W := secondBox (u+2) X (X/T)
  have q := bound S hS W (X/T) X hX o (by
    intro i
    rw [Real.rpow_one]
    dsimp only [W,secondBox]; split <;> exact ⟨by first | exact sm | exact le_rfl,by first | exact sm | exact le_rfl⟩)
    (LinearEquiv.refl K _)
  have prod : (∏ i, W i/(X/T)) = T := by
    rw [Fin.prod_univ_succ]
    simp [W,secondBox,xp.ne',tp.ne']
  rw [prod,Real.rpow_natCast,show ⇑(LinearEquiv.refl K (Vec K (u+2))) = id from rfl,Set.image_id] at q
  apply q.weaken
  gcongr
  exact le_max_left ..

end DimensionGrowth.SharpSeven
