/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentWidths
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres

/-! Original-height point counts for the linear four-space components
of proper five-space sections. The geometric input concerns only the
three normal rows to a four-space meeting a principal open. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- A proper cut and a bounded-complexity locus for the triples of
normals to contained four-spaces meeting its complement. A four-space
has a four-dimensional annihilator, hence twelve parameters for the
three rows once the four-space has been chosen. -/
def sevenfoldFourParentFrameCover (K : Type) [Field K] : Prop :=
  ∃ b D : ℕ, ∀ F : Poly K 9, geoForm 3 F → ¬singularCodim F 1 → 8 ≤ effective F →
    6 ≤ affineDim (gaussCone (geometric F)) →
    ∃ (r : ℕ) (H : Poly (Alg K) 9) (Z : Set (Vec (Alg K) 27)), 0 < r ∧ r ≤ D ∧
      H.IsHomogeneous r ∧ ¬geometric F ∣ H ∧ complexity Z b ∧ dimAtMost Z 16 ∧
      ∀ W : Submodule (Alg K) (Vec (Alg K) 9), finrank (Alg K) W = 5 →
        (∀ y ∈ W, eval y (geometric F) = 0) → (∃ y ∈ W, eval y H ≠ 0) →
        ∀ z : Vec (Alg K) (3*9), (∀ i, (normalFrameMatrix z).row i ∈ coordinateAnnihilator W) → z ∈ Z

private theorem fourComponentPoints_heightCount (K : Type) [Field K] [NumberField K] :
    ∃ c > (0:ℝ), ∀ (F : Poly (Alg K) 9) (V : Submodule (Alg K) (Vec (Alg K) 9)),
      F.IsHomogeneous 3 → finrank (Alg K) V = 6 → (∃ x ∈ V, eval x F ≠ 0) → ∀ B ≥ (1:ℝ),
      CardBound (atHeight {p : Point K 9 | ∃ W ∈ sectionLinearComponents F V 4,
        extendVec (algebraMap K (Alg K)) p.rep ∈ W} B) (c*B^5) := by
  obtain ⟨a,ha,planes⟩ := geometricLinearSpace_height_count K
  refine ⟨3*a^5,by positivity,?_⟩
  intro F V hom dim proper B hB
  obtain ⟨fin,size⟩ := sectionLinearComponents_count F hom V 4 dim proper
  have num : CardBound (sectionLinearComponents F V 4) 3 := ⟨fin,by exact_mod_cast size⟩
  let part (W : sectionLinearComponents F V 4) :=
    atHeight {p : Point K 9 | extendVec (algebraMap K (Alg K)) p.rep ∈ W.val} B
  have each (W) : CardBound (part W) (a^5*B^5) := by
    simpa only [W.property.1,show 4+1 = 5 from rfl,mul_pow] using planes 9 (Alg K) W.val B hB
  rw [mul_assoc]
  exact cardBound_of_set_cover num _ part (by
    rintro p ⟨⟨W,component,mem⟩,height⟩; exact ⟨⟨W,component⟩,mem,height⟩) (by positivity) each

/-- Given the geometric dimension bound, sum at the point's original
height. The bound is uniform in the coefficients over every fixed K. -/
theorem sevenfold_markedFour_of_frameCover (K : Type) [Field K] [NumberField K] {ε : ℝ}
    (hε : 0 < ε) (geometry : sevenfoldFourParentFrameCover K) : sevenfoldMarkedFourEstimate K ε := by
  obtain ⟨b,D,geom⟩ := geometry
  obtain ⟨A,hA,cover⟩ := sevenfold_threeNormalWidthCover K hε
  obtain ⟨g,hg,spans⟩ := sevenfold_threeNormalSpanCount K b
  obtain ⟨c,hc,components⟩ := fourComponentPoints_heightCount K
  obtain ⟨d,hd,cut⟩ := properCubicSection_height_count K 6 D
  let C := A*g*A^2*c
  refine ⟨1,d+C,zero_lt_one,by dsimp [C]; positivity,?_⟩
  intro F B geo hB normal eff _ large
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  let G := geometric F
  let x (p : Point K 9) := extendVec (algebraMap K (Alg K)) p.rep
  obtain ⟨r,H,Z,hr,deg,hom,proper,comp,dim,allRows⟩ := geom F geo normal eff large
  obtain ⟨m,L,num,widths,fit⟩ := cover B unit
  let V (N : Submodule K (Vec K 9)) := baseSpace (coordinateAnnihilator N)
  let spansOf (j : Fin m) := {N : Submodule K (Vec K 9) |
    (∃ z : Fin 3 → Vec K 9, LinearIndependent K z ∧ Submodule.span K (Set.range z) = N ∧
      ∀ i, z i ∈ integralBox K 9 (L j i)) ∧ (∃ y ∈ V N, eval y G ≠ 0) ∧
      ∃ W ∈ sectionLinearComponents G (V N) 4, ∃ y ∈ W, eval y H ≠ 0}
  let part (j : Fin m) := atHeight {p : Point K 9 | ∃ N ∈ spansOf j,
    ∃ W ∈ sectionLinearComponents G (V N) 4, x p ∈ W} B
  have counted (j : Fin m) : CardBound (part j) (g*(A*B)^2*(c*B^5)) := by
    have nspans : CardBound (spansOf j) (g*(A*B)^2) := by
      apply (spans (spansOf j) Z (L j) (widths j).1 (widths j).2.1 comp dim (fun _ h ↦ h.1) ?_).weaken
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
          have nn (i) := zero_le_one.trans ((widths j).1.trans ((widths j).2.1 (Fin.zero_le i)))
          exact mul_nonneg (mul_nonneg (nn 0) (nn 1)) (pow_nonneg (nn 2) _)) (widths j).2.2 2) (zero_le_one.trans hg)
      · intro z _ hN
        let N := Submodule.span K (Set.range z)
        obtain ⟨W,hw,hit⟩ := hN.2.2
        apply allRows W hw.1 hw.2.2 hit
        intro i
        have member : extendVec (algebraMap K (Alg K)) (z i) ∈ baseSpace N :=
          Submodule.subset_span ⟨_,Submodule.subset_span (Set.mem_range_self i),rfl⟩
        have eq : coordinateAnnihilator (V N) = baseSpace N := by
          dsimp only [V]
          rw [baseSpace_coordinateAnnihilator,coordinateAnnihilator_involutive]
        have row : (normalFrameMatrix (geometricFrame z)).row i = extendVec (algebraMap K (Alg K)) (z i) := by
          funext k; simp [normalFrameMatrix,geometricFrame,extendVec]
        exact row ▸ (mem_coordinateAnnihilator _ _).mpr (fun y hy ↦
          (mem_coordinateAnnihilator _ _).mp (eq.symm ▸ member) y (hw.2.1 hy))
    let fibre (N : spansOf j) := atHeight {p : Point K 9 |
      ∃ W ∈ sectionLinearComponents G (V N.val) 4, x p ∈ W} B
    apply cardBound_of_set_cover nspans _ fibre (by
      rintro p ⟨⟨N,hN,mem⟩,height⟩; exact ⟨⟨N,hN⟩,mem,height⟩) (by positivity)
    intro N
    obtain ⟨z,ind,span,_⟩ := N.property.1
    have rank := coordinateAnnihilator_rank N.val
    have rk : finrank K N.val = 3 := by rw [← span,finrank_span_eq_card ind,Fintype.card_fin]
    rw [rk] at rank
    exact components G _ (geo.1.map _) ((baseSpace_finrank _).trans (by omega)) N.property.2.1 B unit
  let kept := {p ∈ sevenfoldMarkedFourParentPoints F B | eval (x p) H ≠ 0}
  have all := cardBound_of_finite_cover kept part (by
    rintro p ⟨⟨hp,z,ind,span,box,properParent,W,component,_,member⟩,onOpen⟩
    obtain ⟨j,fits⟩ := fit p hp.2
    let e := Fin.castLE (by decide : 3 ≤ 8)
    let N := normalPrefix z 3
    have mem : x p ∈ baseSpace W := Submodule.subset_span ⟨_,member,rfl⟩
    have witness : N ∈ spansOf j := ⟨⟨z ∘ e,ind.comp e (Fin.castLE_injective _),
      (normalPrefix_eq_span z (by decide)).symm,fun i ↦
        ⟨(box (e i)).1,fun k v ↦ ((box (e i)).2 k v).trans (fits i)⟩⟩,
      properParent,baseSpace W,component,x p,mem,onOpen⟩
    exact ⟨j,⟨N,witness,baseSpace W,component,mem⟩,hp.2⟩) counted
  have cap : (Fintype.card (Fin m):ℝ)*(g*(A*B)^2*(c*B^5)) ≤ C*B^(7+ε) := by
    rw [Fintype.card_fin]
    calc
      _ ≤ (A*B^ε)*(g*(A*B)^2*(c*B^5)) := mul_le_mul_of_nonneg_right num (by positivity)
      _ = _ := by rw [Real.rpow_add pos 7 ε,Real.rpow_ofNat]; dsimp only [C]; ring
  have outside := (cut G H r (geo.1.map _) geo.2 hom hr deg proper B unit).weaken
    (show d*B^(6+1:ℕ) ≤ d*B^(7+ε) by
      rw [show 6+1 = 7 from rfl,← Real.rpow_ofNat B 7]; gcongr; linarith)
  rw [add_mul]
  apply (outside.union (all.weaken cap)).subset
  intro p hp
  by_cases openAt : eval (x p) H ≠ 0
  · exact Or.inr ⟨hp,openAt⟩
  · exact Or.inl ⟨⟨(MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from hp.1.1)).trans (map_zero _)),
      not_ne_iff.mp openAt⟩,hp.1.2⟩

end DimensionGrowth
