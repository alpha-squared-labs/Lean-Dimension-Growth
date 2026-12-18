/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentWidths
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentCount
public import DimensionGrowth.Sharp.TripleProfiles
public import DimensionGrowth.Sharp.TripleSpans
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldFourParentCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven

def markedPoints {K : Type} [Field K] [NumberField K] (F : Poly K 9) (B : ℝ) :
    Set (Point K 9) :=
  {p ∈ atHeight (hypersurface F) B | ∃ z : Fin 8 → Vec K 9, LinearIndependent K z ∧
    Submodule.span K (Set.range z) = coordinateAnnihilator (K ∙ p.rep) ∧
    (∀ i, z i ∈ integralBox K 9 (pointNormalWidth p i)) ∧
    let U := baseSpace (coordinateAnnihilator (normalPrefix z 3))
    (∃ y ∈ U, eval y (geometric F) ≠ 0) ∧ ∃ W : Submodule (Alg K) (Vec (Alg K) 9),
      W ∈ sectionLinearComponents (geometric F) U 4 ∧ extendVec (algebraMap K (Alg K)) p.rep ∈ W}

def markedEstimate (K : Type) [Field K] [NumberField K] (ε : ℝ) : Prop :=
  ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → 2 ≤ B →
    ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) → 6 ≤ affineDim (gaussCone (geometric F)) →
    CardBound (markedPoints F B) (c*B^(7+ε))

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

theorem markedCount (K : Type) [Field K] [NumberField K] (lattice : Claim.latticeMinima) (geometry : sevenfoldFourParentFrameCover K) : markedEstimate K 0 := by
  obtain ⟨b,D,geom⟩ := geometry
  obtain ⟨A,hA,frame⟩ := pointAnnihilator_orderedFrame lattice K 8
  obtain ⟨g,hg,spans⟩ := tripleCount K b
  obtain ⟨c,hc,components⟩ := fourComponentPoints_heightCount K
  obtain ⟨d,hd,cut⟩ := properCubicSection_height_count K 6 D
  let C := (g*c)*8^16*A^2*2^2
  refine ⟨1,d+C,zero_lt_one,by dsimp [C]; positivity,?_⟩
  intro F B geo hB normal eff _ large
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  let G := geometric F
  let x (p : Point K 9) := extendVec (algebraMap K (Alg K)) p.rep
  obtain ⟨r,H,Z,hr,deg,hom,proper,comp,dim,allRows⟩ := geom F geo normal eff large
  let V (N : Submodule K (Vec K 9)) := baseSpace (coordinateAnnihilator N)
  let spansOf (j : Fin 3 → ℝ) := {N : Submodule K (Vec K 9) |
    (∃ z : Fin 3 → Vec K 9, LinearIndependent K z ∧ Submodule.span K (Set.range z) = N ∧
      ∀ i, z i ∈ integralBox K 9 (j i)) ∧ (∃ y ∈ V N, eval y G ≠ 0) ∧
      ∃ W ∈ sectionLinearComponents G (V N) 4, ∃ y ∈ W, eval y H ≠ 0}
  let part (j : Fin 3 → ℝ) := atHeight {p : Point K 9 | ∃ N ∈ spansOf j,
    ∃ W ∈ sectionLinearComponents G (V N) 4, x p ∈ W} B
  have counted (j : Fin 3 → ℝ) (hj : 1 ≤ j 0) (ord : Monotone j) :
      CardBound (part j) (g*(c*B^5)*j 0^3*j 1^5*j 2^8) := by
    rw [show g*(c*B^5)*j 0^3*j 1^5*j 2^8 = g*j 0^3*j 1^5*j 2^8*(c*B^5) by ring]
    have nspans : CardBound (spansOf j) (g*j 0^3*j 1^5*j 2^8) := by
      apply spans (spansOf j) Z j hj ord comp dim (fun _ h ↦ h.1)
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
  let kept := {p ∈ markedPoints F B | eval (x p) H ≠ 0}
  have all := tripleSum (one_le_mul_of_one_le_of_one_le hA unit)
    (by positivity : 0 < g*(c*B^5)) kept part (by
    rintro p ⟨⟨hp,z,ind,span,box,properParent,W,component,member⟩,onOpen⟩
    obtain ⟨_,_,_,mono,widths,total⟩ := frame p
    let f := pointNormalWidth p
    refine ⟨f 0,f 1,f 2,(widths 0).1,mono (by decide),mono (by decide),?_,?_⟩
    · let e : Fin 8 → Fin 8 := ![0,1,2,2,2,2,2,2]
      calc
        _ = ∏ i : Fin 8, f (e i) := by rw [Fin.prod_univ_eight]; simp [e]; ring
        _ ≤ ∏ i, f i := Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (widths (e i)).1)
          (fun i _ ↦ mono (by fin_cases i <;> decide : e i ≤ i))
        _ ≤ _ := total.trans (mul_le_mul_of_nonneg_left hp.2 (zero_le_one.trans hA))
    intro j x0 x1 x2
    let e := Fin.castLE (by decide : 3 ≤ 8)
    have fits (i : Fin 3) : f (e i) ≤ j i := by fin_cases i; exact x0; exact x1; exact x2
    let N := normalPrefix z 3
    have witness : N ∈ spansOf j := ⟨⟨z ∘ e,ind.comp e (Fin.castLE_injective _),
      (normalPrefix_eq_span z (by decide)).symm,fun i ↦
        ⟨(box (e i)).1,fun k v ↦ ((box (e i)).2 k v).trans (fits i)⟩⟩,
      properParent,W,component,x p,member,onOpen⟩
    exact ⟨⟨N,witness,W,component,member⟩,hp.2⟩) counted
  have cap : g*(c*B^5)*8^16*(A*B)^2*2^2 ≤ C*B^(7:ℕ) := le_of_eq (by unfold C; ring)
  have outside := cut G H r (geo.1.map _) geo.2 hom hr deg proper B unit
  rw [add_zero,Real.rpow_ofNat,add_mul]
  apply (outside.union (all.weaken cap)).subset
  intro p hp
  by_cases openAt : eval (x p) H ≠ 0
  · exact Or.inr ⟨hp,openAt⟩
  · exact Or.inl ⟨⟨(MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from hp.1.1)).trans (map_zero _)),
      not_ne_iff.mp openAt⟩,hp.1.2⟩

end DimensionGrowth.SharpSeven
