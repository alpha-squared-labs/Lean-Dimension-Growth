/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCountingInput
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.FanoLinearComponents
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Data.Set.Card.Arithmetic

public import DimensionGrowth.Sharp.CappedDivisors
public import DimensionGrowth.Sharp.LineBudget
import Mathlib.Tactic

/-! For the normal cubic fourfold it suffices to stop the plane count at
the square root of the point height. The old parameter degree cover and a
grid bound of exponent three then suffice, including linear components. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

open scoped Classical
open SharpCaps
namespace SharpNormal

def parameterPiecePoints (K : Type) [Field K] [NumberField K]
    (F : Poly (Alg K) 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (P : Ideal (Poly (Alg K) 216)) (B : ℝ) :=
  atHeight {x : Point K 6 | eval (extendVec (algebraMap K (Alg K)) x.rep) F = 0 ∧
    ∃ W : Vec K 9, planePluckerVector e (extendVec (algebraMap K (Alg K)) W) ∈ zeroLocus (Alg K) P ∧
      planeHeight (LinearMap.range (chartSectionMap e W)) ≤ Real.sqrt B ∧ x ∈ linearPoints (LinearMap.range (chartSectionMap e W))} B


theorem smallPlanePiece (K : Type) [Field K] [NumberField K] (M : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly (Alg K) 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6)
      (P : Ideal (Poly (Alg K) 216)) (d δ : ℕ), IsProjectiveIdeal P → DimDegree P d δ →
        d ≤ 2 → 0 < δ → δ ≤ M → ∀ B ≥ (1:ℝ), CardBound (parameterPiecePoints K F e P B) (C*B^4) := by
  obtain ⟨G,hg,grid⟩ := geometricCover_height_bound K 216 M
  obtain ⟨a,ha,planes⟩ := linearSpacePoint_height_count K 6 2
  have ap := zero_lt_one.trans_le ha
  refine ⟨5*a*G,by positivity,?_⟩
  intro F e P d δ prime degree dim pos small B bo
  let V (W : Vec K 9) := LinearMap.range (chartSectionMap e W)
  let J (W : Vec K 9) := planeHeight (V W)
  let S := {W : Vec K 9 | planePluckerVector e (extendVec (algebraMap K (Alg K)) W) ∈ zeroLocus (Alg K) P}
  have count (R : ℝ) (hr : 1 ≤ R) : CardBound {W ∈ S | J W ≤ R} (G*R^3) := by
    have h := grid (Alg K) (geometricIdealPoints K P) 3 (by decide) [(P,d,δ)] (by simpa using small)
      (by rintro t ht; obtain rfl := List.mem_singleton.mp ht; exact ⟨prime,degree,pos,by dsimp; omega⟩)
      (fun x hx ↦ ⟨_,List.mem_singleton_self _,hx⟩) R hr
    exact planeChart_parameters_atHeight K e P prime h
  let R := Real.sqrt B
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr bo
  have bp := zero_lt_one.trans_le bo
  obtain ⟨fin,num⟩ := count R hr
  let T := fin.toFinset
  have size : (T.card:ℝ) ≤ G*R^3 := by rwa [←Set.ncard_eq_toFinset_card _ fin]
  have total := heightInitial 2 (by decide) hg J (fun _ ↦ Height.one_le_mulHeight _) S R hr
    (fun t ht _ ↦ count t ht) T (fun _ h ↦ fin.mem_toFinset.mp h)
  have pay := sumCover T (fun W ↦ atHeight (linearPoints (V W)) B)
    (fun W ↦ a*(B^2+B^3/J W)) (fun W _ ↦ planes (V W)
      ((LinearMap.finrank_range_of_inj (chartSectionMap_injective e W)).trans (finrank_fin_fun K)) B bo)
  refine (pay.subset ?_).weaken ?_
  · rintro x ⟨⟨_,W,hW,short,hx⟩,height⟩
    exact ⟨W,fin.mem_toFinset.mpr ⟨hW,short⟩,hx,height⟩
  · simp only [div_eq_mul_inv,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have sq : R^2 = B := Real.sq_sqrt bp.le
    have cube : R^3 ≤ B^2 := by
      rw [←sq,←pow_mul]; exact pow_le_pow_right₀ hr (by decide)
    rw [sq] at total
    calc
      _ ≤ a*(G*B^2*B^2+B^3*(4*G*B)) := by
        have bound := size.trans (mul_le_mul_of_nonneg_left cube hg.le)
        gcongr
      _ = _ := by ring

end SharpNormal
open SharpNormal

def Claim.cubicNormalPlanes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 3 ∧
        planeHeight U ≤ Real.sqrt B ∧ (∀ z ∈ baseSpace U, eval z F = 0) ∧ q ∈ linearPoints U} B) (C*B^4)

theorem Result.cubicNormalPlanes : Claim.cubicNormalPlanes := by
  intro K _ _
  classical
  let ι := algebraMap K (Alg K)
  let Charts := Fin 3 ⊕ Fin 3 ≃ Fin 6
  obtain ⟨M, closures⟩ := cubicFourfold_parameterDegreeCover
  obtain ⟨C,pos,pieceBound⟩ := smallPlanePiece K M
  obtain ⟨D, posD, exceptional⟩ := properCubicFourfoldSection_height_count K 6935
  let L := (Fintype.card Charts : ℝ) * M * C
  have posL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨D+L, by linarith, ?_⟩
  intro F hom irr rank sing B hB
  obtain ⟨r, G, hr, small, hg, proper, covers⟩ := closures (Alg K) F hom irr rank sing
  let S (e : Charts) := cubicPlanesMeetingOpen F G e
  choose pieces total props cover using covers
  let T (e : Charts) := ⋃ i : Fin (pieces e).length, parameterPiecePoints K F e ((pieces e).get i).1 B
  have chart (e : Charts) : CardBound (T e) ((M:ℝ)*C*B^4) := by
    let comp := pieces e
    let δs := comp.map (fun t ↦ t.2.2)
    have length : comp.length ≤ M := by
      have le := δs.length_nsmul_le_sum 1 (by
        intro a ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha; exact (props e _ ht).2.2.1)
      exact (by simpa [δs] using le : comp.length ≤ δs.sum).trans (total e)
    have each (i : Fin comp.length) : CardBound (parameterPiecePoints K F e (comp.get i).1 B) (C*B^4) := by
      have mem := comp.get_mem i
      obtain ⟨_, prime, positive, degree, dim, _⟩ := props e _ mem
      have le : (comp.get i).2.2 ≤ δs.sum := List.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        _ (List.mem_map_of_mem mem)
      exact pieceBound F e _ _ _ prime degree dim positive (le.trans (total e)) B hB
    refine (cardBound_of_finite_cover (T e) _ (fun _ hx ↦ Set.mem_iUnion.mp hx) each).weaken ?_
    rw [Fintype.card_fin, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast length) (by positivity)
  let all := ⋃ e, T e
  have allBound : CardBound all (L*B^4) := by
    have c := cardBound_of_finite_cover all T (fun _ hx ↦ Set.mem_iUnion.mp hx) chart
    simpa only [L, mul_assoc] using c
  let E := atHeight {q : Point K 6 | let x := extendVec ι q.rep; eval x F = 0 ∧ eval x G = 0} B
  have exc : CardBound E (D*B^4) := exceptional F G r hom irr hg hr small proper B hB
  have sub : atHeight {q : Point K 6 | ∃ U : Submodule K (Vec K 6), finrank K U = 3 ∧
      planeHeight U ≤ Real.sqrt B ∧ (∀ z ∈ baseSpace U, eval z F = 0) ∧ q ∈ linearPoints U} B ⊆ E ∪ all := by
    rintro q ⟨⟨U, dim, short, contained, inside⟩, height⟩
    let x := extendVec ι q.rep
    have mem : x ∈ baseSpace U := Submodule.subset_span ⟨q.rep, inside, rfl⟩
    have onF := contained x mem
    by_cases onG : eval x G = 0
    · exact Or.inl ⟨⟨onF, onG⟩, height⟩
    · obtain ⟨e, W, eq, base⟩ := rationalPlane_chart U dim
      have hW : extendVec ι W ∈ S e := ⟨fun z hz ↦ contained z (base.ge hz), x, base.le mem, onG⟩
      let v := planePluckerVector e (extendVec ι W)
      have onCone : v ∈ planePluckerCone e (S e) := ⟨_, hW, 1, one_smul _ _⟩
      obtain ⟨t, ht, onP⟩ := (cover e v (planePluckerVector_ne_zero e (extendVec ι W))).mp
        (zeroLocus_vanishingIdeal_le _ onCone)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨i,
        ⟨⟨onF, W, onP, eq ▸ short, eq ▸ inside⟩, height⟩⟩⟩)
  have finite := exc.1.union allBound.1
  refine ⟨finite.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub finite)).trans ?_⟩
  calc
    _ ≤ (E.ncard : ℝ) + all.ncard := by exact_mod_cast Set.ncard_union_le E all
    _ ≤ D*B^4 + L*B^4 := add_le_add exc.2 allBound.2
    _ = _ := (add_mul ..).symm

end DimensionGrowth
