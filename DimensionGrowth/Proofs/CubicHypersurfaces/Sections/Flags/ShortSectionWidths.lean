/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import Mathlib.Data.Set.Card.Arithmetic

/-! Summation over four relative lattice minima in short projective
three-spaces. The height D is the original Plücker height. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- Counting frames modulo integral shears saves a factor P/J⁴, where
P is the product of the four widths and J is the smallest width. -/
theorem shortSection_width_count (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (S : Set (Submodule K (Vec K (m+1)))) (L : Fin 4 → ℝ), 1 ≤ L 0 →
      (∀ i, L 0 ≤ L i) → (∀ U ∈ S, finrank K U = 4 ∧ ∀ i, 2*relMinimum U (i.val+1) ≤ L i) →
      CardBound S (C*(∏ i, L i)^m*L 0^4) := by
  let n := 4*(m+1)
  obtain ⟨C, hc, count⟩ := grassmannFrame_count K (n+1) 3 m
  refine ⟨C, hc, ?_⟩
  intro S L unit small members
  let Z := (Set.univ : Set (Vec (Alg K) n))
  let chart : Chart (Alg K) n := ⟨[], []⟩
  have compl : complexity Z (n+1) :=
    ⟨by omega, [chart], by simp, by simp [chart, Chart.bounded], by simp [chart, Chart.carrier, Z]⟩
  have dim : dimAtMost Z (n:ℤ) := Or.inr ⟨n, affineDim_univ n, le_rfl⟩
  have frames U (hu : U ∈ S) := frame_of_minimumWidths U (members U hu).1 L (members U hu).2
  simpa only [pow_zero, div_one] using count S Z 0 L (Nat.zero_le _) unit small compl dim frames
    (fun _ _ _ ↦ Set.mem_univ _)

private theorem sectionWidth_product {M B D J P β : ℝ} (m : ℕ)
    (hM : 1 ≤ M) (hB : 0 < B) (hD : 1 ≤ D) (hJ : 1 ≤ J) (hβ : β ≤ 4)
    (jp : J^4 ≤ P) (pd : P ≤ M*D) :
    P^m*J^4*(B/J)^β ≤ M^((m:ℝ)+(1-β/4)) * (D^((m:ℝ)+(1-β/4)) * B^β) := by
  have pj := zero_lt_one.trans_le hJ
  have pp := (pow_pos pj 4).trans_le jp
  have pos : 0 ≤ 1-β/4 := by linarith
  have jpow : J^4/J^β = (J^4)^(1-β/4) := by
    rw [← Real.rpow_natCast_mul pj.le, ← Real.rpow_ofNat J 4, ← Real.rpow_sub pj]
    congr 1
    push_cast
    ring
  have ppow : P^m*P^(1-β/4) = P^((m:ℝ)+(1-β/4)) := by rw [Real.rpow_add pp, Real.rpow_natCast]
  calc
    _ = B^β*(P^m*(J^4/J^β)) := by rw [Real.div_rpow hB.le pj.le]; ring
    _ ≤ B^β*P^((m:ℝ)+(1-β/4)) := by rw [jpow, ← ppow]; gcongr
    _ ≤ B^β*(M*D)^((m:ℝ)+(1-β/4)) := by gcongr
    _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hM) (zero_le_one.trans hD)]; ring

/-- The numerical sum of the first-minimum weights over any finite
family of three-spaces. The family can depend on the equation or the
height bound, and may include intersecting spaces. -/
theorem shortSection_minimum_weight (K : Type) [Field K] [NumberField K] (m : ℕ) (β η : ℝ)
    (hβ : 0 ≤ β) (upper : β ≤ 4) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ B D : ℝ, 2 ≤ B → 1 ≤ D →
      ∀ S : Finset (Submodule K (Vec K (m+1))), (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D) →
        ∑ U ∈ S, (B/relMinimum U 1)^β ≤ C*(D^(((m:ℝ)+(1-β/4))+η)*B^β) := by
  classical
  obtain ⟨M, hM, cover⟩ := shortSubspace_minimumWidthCover K (m+1) 4 (by decide) η hη
  obtain ⟨G, hG, frames⟩ := shortSection_width_count K m
  let γ := (m:ℝ)+(1-β/4)
  let V := G*(4:ℝ)^β*M^γ
  have hv : 0 < V := by dsimp only [V]; positivity
  refine ⟨M*V, by positivity, ?_⟩
  intro B D hb hD S small
  have pb : 0 < B := by linarith
  obtain ⟨b,L,num,widths,bins⟩ := cover D hD
  let idx (U : S) := (bins U.val (small _ U.property).1 (small _ U.property).2).choose
  let part (j : Fin b) := Finset.univ.filter (fun U : S ↦ idx U = j)
  let layer (j : Fin b) := (part j).map (Function.Embedding.subtype (fun U ↦ U ∈ S))
  let f (U : Submodule K (Vec K (m+1))) := (B/relMinimum U 1)^β
  have each (j : Fin b) : ∑ U ∈ layer j, f U ≤ V*(D^γ*B^β) := by
    let J := L j 0
    let P := ∏ i, L j i
    have hJ : 1 ≤ J := (widths j).1 0
    have pj := zero_lt_one.trans_le hJ
    have jp : J^4 ≤ P := by
      simpa only [Fin.prod_const] using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ _ ↦ pj.le) (fun i _ ↦ (widths j).2.1 i)
    have member (U) (mem : U ∈ layer j) : U ∈ S ∧
        ∀ i, L j i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L j i := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp mem
      exact ⟨u.property, (Finset.mem_filter.mp hu).2 ▸
        (bins u.val (small _ u.property).1 (small _ u.property).2).choose_spec⟩
    have count := frames (layer j) (L j) hJ (widths j).2.1 (fun U h ↦
      ⟨(small U (member U h).1).1,fun i ↦ ((member U h).2 i).2⟩)
    have card : ((layer j).card:ℝ) ≤ G*P^m*J^4 := by simpa only [Set.ncard_coe_finset] using count.2
    have per (U) (mem : U ∈ layer j) : f U ≤ (4*(B/J))^β := by
      have r := (small U (member U mem).1).1
      have pm := zero_lt_one.trans_le (relMinimum_one_le U (by decide : 1 ≤ 1) (by omega))
      have first : J ≤ 4*relMinimum U 1 := ((member U mem).2 0).1
      apply Real.rpow_le_rpow (div_nonneg pb.le pm.le) _ hβ
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ pm pj).mpr ((mul_le_mul_of_nonneg_left first pb.le).trans_eq (by ring))
    calc
      _ ≤ ∑ _U ∈ layer j, (4*(B/J))^β := Finset.sum_le_sum per
      _ = ((layer j).card:ℝ)*(4*(B/J))^β := by simp
      _ ≤ G*P^m*J^4*(4*(B/J))^β := mul_le_mul_of_nonneg_right card (by positivity)
      _ = (G*4^β)*(P^m*J^4*(B/J)^β) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (div_nonneg pb.le pj.le)]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sectionWidth_product m hM pb hD hJ upper jp (widths j).2.2)
        (by positivity : 0 ≤ G*4^β)).trans_eq (by dsimp [V,γ]; ring)
  calc
    _ = ∑ j, ∑ U ∈ layer j, f U := by
      simp only [layer,Finset.sum_map]
      rw [← S.sum_coe_sort f]
      exact (Finset.sum_fiberwise_of_maps_to (fun (u : S) _ ↦ Finset.mem_univ (idx u)) (fun u ↦ f u.val)).symm
    _ ≤ ∑ _j : Fin b, V*(D^γ*B^β) := Finset.sum_le_sum (fun j _ ↦ each j)
    _ = (b:ℝ)*(V*(D^γ*B^β)) := by simp
    _ ≤ (M*D^η)*(V*(D^γ*B^β)) := mul_le_mul_of_nonneg_right num (by positivity)
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hD) ((m:ℝ)+(1-β/4))]; dsimp only [γ]; ring

/-- Sum a uniform point bound on the subspaces in their original embedding. -/
theorem shortSection_minimum_sum (K : Type) [Field K] [NumberField K] (m : ℕ) (β c η : ℝ)
    (hβ : 0 ≤ β) (upper : β ≤ 4) (hc : 0 < c) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B D : ℝ), 2 ≤ B → 1 ≤ D →
      ∀ S : Set (Submodule K (Vec K (m+1))), (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ D) →
      ∀ T : S → Set (Point K (m+1)), (∀ U, CardBound (T U) (c*(B/relMinimum U.val 1)^β)) →
        CardBound (⋃ U, T U) (C * (D^(((m:ℝ)+(1-β/4))+η) * B^β)) := by
  classical
  obtain ⟨W,hW,weights⟩ := shortSection_minimum_weight K m β η hβ upper hη
  obtain ⟨_,_,ambient⟩ := ambientSubspaces_height_count K (m+1) 4 (by decide) 1 zero_lt_one
  refine ⟨c*W,mul_pos hc hW,?_⟩
  intro B D hB hD S small T points
  have finite := (ambient D hD).1.subset small
  let _ := finite.fintype
  refine ⟨Set.finite_iUnion (fun U ↦ (points U).1), ?_⟩
  calc
    _ ≤ ∑ U : S, ((T U).ncard:ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype T
    _ ≤ ∑ U : S, c*(B/relMinimum U.val 1)^β := Finset.sum_le_sum fun U _ ↦ (points U).2
    _ ≤ c*(W*(D^(((m:ℝ)+(1-β/4))+η)*B^β)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc.le
      simpa only [← Finset.sum_set_coe] using weights B D hB hD S.toFinset (fun U h ↦ small U (Set.mem_toFinset.mp h))
    _ = _ := (mul_assoc ..).symm

/-- Converting an estimate in Plücker height to the original point height. -/
theorem shortSection_height_power {m : ℕ} {D A B b γ β : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 < B) (hγ : 0 ≤ γ) (cap : D^m ≤ A*B^b) :
    D^((m:ℝ)*γ)*B^β ≤ A^γ*B^(b*γ+β) := by
  rw [Real.rpow_natCast_mul hD]
  calc
    _ ≤ (A*B^b)^γ * B^β := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (pow_nonneg hD _) cap hγ) (Real.rpow_nonneg hB.le _)
    _ = _ := by rw [Real.mul_rpow hA (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le, Real.rpow_add hB]; ring

end DimensionGrowth
