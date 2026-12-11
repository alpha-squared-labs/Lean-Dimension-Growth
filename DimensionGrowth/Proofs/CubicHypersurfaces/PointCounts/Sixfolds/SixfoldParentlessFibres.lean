/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldShortSpaces
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.OpenFrameMultiplicity
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount

/-! The point incidence for the parentless part of the short-section counts for cubic fivefolds
and sixfolds. A quadratic height count in each good point fibre suffices at the critical cutoff.
The open and the implied constant are both uniform in the point. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A uniform polynomial cut on the cubic and a quadratic bound in `H` for
parentless four-dimensional vector subspaces through each retained rational point.
The height uses the original Plücker coordinates in `K^8`. -/
def sixfoldParentlessFibreCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (M : ℕ) (a : ℝ), 0 < a ∧ ∀ (F : Poly K 8), geoForm 3 F → ¬singularCodim F 1 →
      6 ≤ effective F → ∃ (r : ℕ) (G : Poly (Alg K) 8), 0 < r ∧ r ≤ M ∧ G.IsHomogeneous r ∧ ¬geometric F ∣ G ∧
      (∀ x, eval x (geometric F) = 0 → eval x G ≠ 0 →
        (cubicCodimThreeThrough (geometric F) x).Finite ∧ (cubicCodimThreeThrough (geometric F) x).ncard ≤ 6) ∧
      ∀ x : Vec K 8, eval x F = 0 → eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0 →
        ∀ H ≥ (1:ℝ), CardBound {W : Submodule K (Vec K 8) | finrank K W = 4 ∧ planeHeight W ≤ 2*H ∧
          (∀ z ∈ W, eval z F = 0) ∧ x ∈ W ∧ ¬∃ P : Submodule (Alg K) (Vec (Alg K) 8),
            finrank (Alg K) P = 5 ∧ (∀ z ∈ P, eval z (geometric F) = 0) ∧ baseSpace W ≤ P} (a*H^2)

private theorem witnessIncidence_sum {ι α : Type*} [Fintype ι] (X : Finset α) (W : ι → Finset α)
    (inside : ∀ i, W i ⊆ X) {b : ℝ} (fibres : ∀ x ∈ X, CardBound {i | x ∈ W i} b) :
    (∑ i, ((W i).card:ℝ)) ≤ X.card*b := by
  classical
  have row (i : ι) : ((W i).card:ℝ) = ∑ x ∈ X, if x ∈ W i then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have eq : X.filter (fun x ↦ x ∈ W i) = W i := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hx ↦ ⟨inside i hx, hx⟩⟩
    simp [eq]
  have col (x : α) (hx : x ∈ X) : (∑ i, if x ∈ W i then (1:ℝ) else 0) ≤ b := by
    have h := fibres x hx
    have eq : {i | x ∈ W i} = ((Finset.univ.filter fun i ↦ x ∈ W i : Finset ι) : Set ι) := by ext; simp
    simpa only [← Finset.sum_filter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,eq,Set.ncard_coe_finset]
      using h.2
  calc
    _ = ∑ i, ∑ x ∈ X, if x ∈ W i then (1:ℝ) else 0 := Finset.sum_congr rfl (fun i _ ↦ row i)
    _ = ∑ x ∈ X, ∑ i, if x ∈ W i then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _ ∈ X, b := Finset.sum_le_sum col
    _ = _ := by simp

theorem sixfoldParentlessCount_of_points_and_fibres (pointBounds : SixfoldWeakPointBounds)
    (pointFibres : sixfoldParentlessFibreCount) : sixfoldParentlessCount := by
  classical
  intro K _ _
  obtain ⟨M,a,ha,geometry⟩ := pointFibres K
  obtain ⟨c,hc,many⟩ := minimumFrame_manyOpenWitnesses K 8 4 M (by decide)
  obtain ⟨b,hb,boxes⟩ := sixfold_weakBoxCount_of_points pointBounds K
  obtain ⟨u,_,ambient⟩ := ambientSubspaces_height_count K 8 4 (by decide) 1 (by norm_num)
  let C := 2*c*b*c^(25/4:ℝ)*a
  refine ⟨M,C,by dsimp [C]; positivity,?_⟩
  intro F geo normal rank
  obtain ⟨r,G,hr,deg,hom,proper,parents,count⟩ := geometry F geo normal rank
  refine ⟨r,G,hr,deg,hom,proper,parents,?_⟩
  intro H hH
  let ι := algebraMap K (Alg K)
  let T := H^(2/3:ℝ)
  let S := {W : Submodule K (Vec K 8) | finrank K W = 4 ∧ planeHeight W ≤ 2*H ∧
    (∀ x ∈ W, eval x F = 0) ∧ relMinimum W 4 ≤ T ∧ (∃ x ∈ W, eval (extendVec ι x) G ≠ 0) ∧
    ¬∃ P : Submodule (Alg K) (Vec (Alg K) 8), finrank (Alg K) P = 5 ∧ (∀ x ∈ P, eval x (geometric F) = 0) ∧ baseSpace W ≤ P}
  have finite : S.Finite := (ambient (2*H) (by linarith)).1.subset fun W h ↦ ⟨h.1,h.2.1⟩
  let _ := finite.fintype
  have hp := zero_lt_one.trans_le hH
  have hT : 1 ≤ T := Real.one_le_rpow hH (by norm_num)
  have tp := zero_lt_one.trans_le hT
  choose pts lower valid using fun W : S ↦ many W.val W.property.1 G r hom hr deg W.property.2.2.2.2.1 T hT W.property.2.2.2.1
  let X := {x ∈ zeroBox F (c*T) | eval (extendVec ι x) G ≠ 0}
  have nX : CardBound X (b*(c*T)^(25/4:ℝ)) := (boxes F geo _ (one_le_mul_of_one_le_of_one_le hc hT)).subset fun _ h ↦ h.1
  let grid := nX.1.toFinset
  have inX (W : S) (x : Vec K 8) (h : x ∈ pts W) : x ∈ grid := by
    obtain ⟨inside,box,good⟩ := valid W x h
    exact nX.1.mem_toFinset.mpr ⟨⟨box,W.property.2.2.1 _ inside⟩,good⟩
  have per (x : Vec K 8) (hx : x ∈ grid) : CardBound {W : S | x ∈ pts W} (a*H^2) := by
    obtain ⟨onF,good⟩ := nX.1.mem_toFinset.mp hx
    have bound := count x onF.2 good H hH
    have accepts : Set.MapsTo Subtype.val {W : S | x ∈ pts W}
        {W : Submodule K (Vec K 8) | finrank K W = 4 ∧ planeHeight W ≤ 2*H ∧
          (∀ z ∈ W, eval z F = 0) ∧ x ∈ W ∧ ¬∃ P : Submodule (Alg K) (Vec (Alg K) 8),
            finrank (Alg K) P = 5 ∧ (∀ z ∈ P, eval z (geometric F) = 0) ∧ baseSpace W ≤ P} :=
      fun W w ↦ ⟨W.property.1,W.property.2.1,W.property.2.2.1,(valid W x w).1,W.property.2.2.2.2.2⟩
    exact ⟨Set.toFinite _,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn Subtype.val accepts
      Subtype.val_injective.injOn bound.1)).trans bound.2⟩
  have mass := witnessIncidence_sum grid pts inX per
  have upper : (grid.card:ℝ) ≤ b*(c*T)^(25/4:ℝ) := by simpa only [grid,← Set.ncard_eq_toFinset_card] using nX.2
  have total : (S.ncard:ℝ)*T^4 ≤ (2*c*H)*(b*(c*T)^(25/4:ℝ)*(a*H^2)) := calc
    _ = ∑ _ : S, T^4 := by simp [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    _ ≤ ∑ W : S, (2*c*H)*(pts W).card := Finset.sum_le_sum (fun W _ ↦ (lower W).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left W.property.2.1 (zero_le_one.trans hc)).trans_eq
        (by ring)) (Nat.cast_nonneg _)))
    _ = (2*c*H)*∑ W : S, ((pts W).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass.trans (mul_le_mul_of_nonneg_right upper (by positivity))) (by positivity)
  refine ⟨finite,(mul_le_mul_iff_left₀ (pow_pos tp 4)).mp (total.trans_eq ?_)⟩
  have tSplit : T^(25/4:ℝ) = H^(3/2:ℝ)*T^4 := by
    rw [show (25/4:ℝ) = 9/4+4 by norm_num,Real.rpow_add tp,Real.rpow_ofNat]
    congr 1
    dsimp only [T]; rw [← Real.rpow_mul hp.le]; norm_num
  rw [Real.mul_rpow (zero_le_one.trans hc) tp.le,tSplit,
    show (9/2:ℝ) = 3+3/2 by norm_num,Real.rpow_add hp,Real.rpow_ofNat]
  dsimp only [C]; ring

theorem sixfoldParentlessCount_of_fibres (pub : Claim.publishedCounting)
    (pointFibres : sixfoldParentlessFibreCount) : sixfoldParentlessCount :=
  sixfoldParentlessCount_of_points_and_fibres (sixfoldWeakPointBounds_of_published pub) pointFibres

end DimensionGrowth
