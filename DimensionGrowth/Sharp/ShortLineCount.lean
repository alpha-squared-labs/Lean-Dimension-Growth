/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticPairs
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Tactic

/-! Summing the short line estimate in the original Plücker height. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpQuartic

theorem countByFrames (K : Type) [Field K] [NumberField K] (m k : ℕ) (hm : 2 ≤ m) :
    ∃ A ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K (m+2), geoForm (k+2) F →
      ∀ W M : ℝ, 1 ≤ M →
      (∀ R, 2 ≤ R → R ≤ W → CardBound (atHeight (hypersurface F) R) (M*R^m)) →
      ∀ T ⊆ onLines F, ∀ L : Fin 2 → ℝ, 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      2*A*(∏ i, L i) ≤ W →
      (∀ U ∈ T, ∀ i, 2*relMinimum U (i.val+1) ≤ L i) →
      CardBound T (C*M*(∏ i, L i)^(m-1)*L 0^2) := by
  obtain ⟨A,ha,shear⟩ := integralFrameMultiplicity K
  obtain ⟨c,hc,pairs⟩ := pairCount K m k hm
  have ap := zero_lt_one.trans_le ha
  refine ⟨A,ha,c*(A^2)^m,by positivity,?_⟩
  intro F geo W M hM points T incl L unit order cap cover
  let P := ∏ i, L i
  let J := L 0
  have jp := zero_lt_one.trans_le unit
  have prod : P = L 0 * L 1 := Fin.prod_univ_two L
  have term (i) : L i ≤ P := by
    dsimp only [P]
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_left (jp.le.trans (order i))
      (Finset.one_le_prod₀ fun j _ ↦ unit.trans (order j))
  have pp := jp.trans_le (term 0)
  have small (i) : 2*(A*L i) ≤ W := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (term i) (by positivity : (0:ℝ) ≤ 2*A)).trans cap
  let Y := pairSet F (A*L 0) (A*L 1)
  have y : CardBound Y (c*M*(A*L 0*(A*L 1))^m) :=
    pairs F geo _ _ W M (one_le_mul_of_one_le_of_one_le ha unit)
      (one_le_mul_of_one_le_of_one_le ha (unit.trans (order 1))) (small 0) (small 1) hM points
  let spanOf (z : Fin 2 → Vec K (m+2)) := Submodule.span K (Set.range z)
  have many (U) (hu : U ∈ T) :
      ∃ E : Finset (Fin 2 → Vec K (m+2)), P/J^2 ≤ E.card ∧
        ∀ w ∈ E, w ∈ Y ∧ spanOf w = U := by
    obtain ⟨z,li,hz,box⟩ := frame_of_minimumWidths U (incl hu).1 L (cover U hu)
    obtain ⟨E,size,data⟩ := shear 1 _ z L unit order li box
    refine ⟨E,size,?_⟩
    intro w hw
    obtain ⟨_,eq,widths⟩ := data w hw
    have eq' := eq.trans hz
    exact ⟨⟨widths 0,widths 1,eq'.symm ▸ incl hu⟩,eq'⟩
  have sub : T ⊆ spanOf '' Y := by
    intro U hu
    obtain ⟨E,size,data⟩ := many U hu
    have pos : (0:ℝ) < E.card := lt_of_lt_of_le (by dsimp [J]; positivity) size
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.cast_pos.mp pos)
    exact ⟨w,data w hw⟩
  have finite := (y.1.image spanOf).subset sub
  let G := y.1.toFinset
  have fibre (U) (hU : U ∈ finite.toFinset) :
      P/J^2 ≤ ((G.filter fun z ↦ spanOf z = U).card : ℝ) := by
    obtain ⟨E,size,data⟩ := many U (finite.mem_toFinset.mp hU)
    apply size.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro w hw
    exact Finset.mem_filter.mpr ⟨y.1.mem_toFinset.mpr (data w hw).1,(data w hw).2⟩
  have total : (T.ncard : ℝ) * (P/J^2) ≤ c*M*(A*L 0*(A*L 1))^m := calc
    _ = ∑ _U ∈ finite.toFinset, P/J^2 := by simp [← Set.ncard_eq_toFinset_card]
    _ ≤ ∑ U ∈ finite.toFinset, ((G.filter fun z ↦ spanOf z = U).card : ℝ) := Finset.sum_le_sum fibre
    _ ≤ (G.card : ℝ) := by
      exact_mod_cast ((Finset.sum_card_fiberwise_eq_card_filter G finite.toFinset spanOf).le.trans
        (Finset.card_filter_le ..))
    _ ≤ _ := by simpa only [G,←Set.ncard_eq_toFinset_card] using y.2
  refine ⟨finite,?_⟩
  rw [←mul_div_assoc,div_le_iff₀ (by dsimp only [J]; positivity)] at total
  apply le_of_mul_le_mul_right _ pp
  apply total.trans_eq
  change _ = c*(A^2)^m*M*P^(m-1)*J^2*P
  rw [show A*L 0*(A*L 1) = A^2*P by rw [prod]; ring,mul_pow _ P]
  have power : P^m = P^(m-1)*P := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [power]
  ring

theorem shortCount (K : Type) [Field K] [NumberField K] (m k : ℕ) (hm : 2 ≤ m) :
    ∃ E > (0:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K (m+2), geoForm (k+2) F →
      ∀ W M : ℝ, 1 ≤ M →
      (∀ R, 2 ≤ R → R ≤ W → CardBound (atHeight (hypersurface F) R) (M*R^m)) →
      ∀ D ≥ (1:ℝ), E*D ≤ W →
      CardBound {U ∈ onLines F | planeHeight U ≤ D} (C*M*D^m) := by
  obtain ⟨A,ha,c,hc,frames⟩ := countByFrames K m k hm
  obtain ⟨a,one,mins⟩ := latticeMinima K (m+2)
  have ap := zero_lt_one.trans_le one
  refine ⟨2*A*(4^2*a),by positivity,c*(4^2*a)^m*2^2,by positivity,?_⟩
  intro F geo W M unit points D hd small
  let S := {U ∈ onLines F | planeHeight U ≤ D}
  let μ (U : Submodule K (Vec K (m+2))) (i : Fin 2) := relMinimum U (i.val+1)
  have minimum : ∀ U ∈ S, 1 ≤ μ U 0 ∧ (∀ i, μ U 0 ≤ μ U i) ∧ (∏ i, μ U i) ≤ a*D := by
    rintro U ⟨⟨dim,_⟩,low⟩
    refine ⟨relMinimum_one_le U (by simp) (by simp [dim]),fun i ↦ relMinimum_mono U
      (by simp) (by omega),?_⟩
    have prod := (mins U).2.1
    rw [dim] at prod
    exact prod.trans (mul_le_mul_of_nonneg_left low ap.le)
  have mp := zero_lt_one.trans_le unit
  refine (SharpBox.sumProfiles 1 (m-1) S μ (one_le_mul_of_one_le_of_one_le one hd)
    (mul_pos hc mp).le minimum ?_).weaken (le_of_eq ?_)
  · intro L lo order prod
    exact frames F geo W M unit points {U ∈ S | ∀ i, 2*μ U i ≤ L i} (fun _ h ↦ h.1.1) L lo order
      (by rw [prod]; convert small using 1; ring) (fun _ h ↦ h.2)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m),←mul_assoc (4^2:ℝ) a D,mul_pow _ D]
    ring

end DimensionGrowth.SharpQuartic
