/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights

/-! Integral normal coordinates for the flag quotient. A Grassmann pivot
on the image of `W` selects some of the original annihilator rows. All
selected width factors are at least one, so the full height budget of
`D` bounds their product even after omitting any further columns. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

/-- The chosen map represents the actual cosets of `D` in `W`. Its
normal coordinates are integral on the original lattice, uniformly in
`W`. -/
theorem flagQuotientCoordinates (K : Type) [Field K] [NumberField K] (n m b : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ D W : Submodule K (Vec K n), D ≤ W →
      finrank K (coordinateAnnihilator D) = m → finrank K W = b+finrank K D →
      ∃ (q : Vec K n →ₗ[K] Vec K b) (w : Vec ℝ b),
        Function.Surjective (q.comp W.subtype) ∧ D ≤ LinearMap.ker q ∧
        (∀ x ∈ W, ∀ y ∈ W, q x = q y ↔ D.mkQ x = D.mkQ y) ∧
        (∀ i, 1 ≤ w i) ∧ (∏ i, w i) ≤ C*planeHeight D ∧
          ∀ B ≥ (1:ℝ), Set.MapsTo q (integralBox K n B) (rectBox fun i ↦ w i*B) := by
  classical
  obtain ⟨C,hC,frames⟩ := shortVertexImageWidths K n m
  refine ⟨C,hC,?_⟩
  intro D W sub nr wr
  obtain ⟨P,v,_,ker,unit,volume,widths⟩ := frames D nr
  let V := W.map P
  have ranks := (P.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, W.range_subtype, LinearMap.ker_comp,ker,
    (Submodule.comapSubtypeEquivOfLe sub).finrank_eq] at ranks
  have Vrank : finrank K V = b := by dsimp [V]; omega
  have bm : b ≤ m := by have := V.finrank_le; simpa [Vrank] using this
  obtain ⟨e,A,chart,_⟩ := subspace_frameChart (r := b) (s := m-b) (by omega) V Vrank
  let j : Fin b ↪ Fin m := ⟨fun i ↦ e (.inl i),e.injective.comp Sum.inl_injective⟩
  let proj : Vec K m →ₗ[K] Vec K b := LinearMap.pi fun i ↦ LinearMap.proj (j i)
  have inv (a : Vec K b) : proj (chartSectionMap e A a) = a := by
    funext i
    change chartVector e a (a ᵥ* entryMatrix A) (e (.inl i)) = a i
    simp [chartVector]
  let q := proj.comp P
  have qker : D ≤ LinearMap.ker q := fun u hu ↦ by
    change proj (P u) = 0
    rw [show P u = 0 from (show u ∈ LinearMap.ker P from ker.symm ▸ hu), map_zero]
  have recover (u) (hu : u ∈ W) : chartSectionMap e A (q u) = P u := by
    have inV : P u ∈ V := Submodule.mem_map_of_mem hu
    obtain ⟨a,ha⟩ := chart ▸ inV
    change chartSectionMap e A (proj (P u)) = P u
    rw [←ha,inv]
  refine ⟨q,v ∘ j,?_,qker,?_,fun i ↦ unit _,?_,fun B hB x hx i ↦ widths B hB hx (j i)⟩
  · intro a
    obtain ⟨x,hx,eq⟩ : chartSectionMap e A a ∈ V := chart.symm ▸ LinearMap.mem_range_self _ _
    exact ⟨⟨x,hx⟩, (congrArg proj eq).trans (inv a)⟩
  · intro x hx y hy
    rw [← sub_eq_zero,← q.map_sub,← sub_eq_zero (a := D.mkQ x),← D.mkQ.map_sub]
    change q (x-y) = 0 ↔ Submodule.Quotient.mk (x-y) = (0 : Vec K n ⧸ D)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h ↦ ker ▸ (show P (x-y) = 0 from (recover _ (W.sub_mem hx hy)).symm.trans (h ▸ map_zero _)),
      fun h ↦ qker h⟩
  · calc
      _ = ∏ i ∈ Finset.univ.map j, v i := (Finset.prod_map ..).symm
      _ ≤ ∏ i, v i := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ ↦ zero_le_one.trans (unit i)) (fun i _ _ ↦ unit i)
      _ ≤ _ := volume

/-- Every product omitting a coordinate pays for just `b-1` original
widths, while retaining the one Plücker height factor. -/
theorem flagQuotient_omittedWidth {b : ℕ} (w : Vec ℝ b) {J B : ℝ}
    (unit : ∀ i, 1 ≤ w i) (volume : (∏ i, w i) ≤ J) (hB : 0 ≤ B) (j : Fin b) :
    (∏ i ∈ Finset.univ.erase j, w i*B) ≤ J*B^(b-1) := by
  classical
  have cap : (∏ i ∈ Finset.univ.erase j, w i) ≤ J :=
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ ↦ zero_le_one.trans (unit i)) (fun i _ _ ↦ unit i)).trans volume
  simpa [Finset.prod_mul_distrib] using mul_le_mul_of_nonneg_right cap (pow_nonneg hB (b-1))

end DimensionGrowth
