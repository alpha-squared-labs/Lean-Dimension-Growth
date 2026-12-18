/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FrameCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Tactic

/-! Count subspaces using projective points on the original hypersurface
for all columns. Only the product of their height bounds matters. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace SharpCaps

def flats {K : Type} [Field K] {n : ℕ} (F : Poly K n) (r : ℕ) :=
  {U : Submodule K (Vec K n) | finrank K U = r ∧ ∀ x ∈ U, eval x F = 0}

theorem projectiveFrame {K : Type} [Field K] [NumberField K] {n r : ℕ} (F : Poly K n)
    (U : Submodule K (Vec K n)) (inF : U ∈ flats F r) (L : Fin r → ℝ)
    (unit : ∀ i, 1 ≤ L i) (width : ∀ i, 2*relMinimum U (i.val+1) ≤ L i) :
    ∃ p : Fin r → Point K n, (∀ i, p i ∈ atHeight (hypersurface F) (2*L i)) ∧
      Submodule.span K (Set.range fun i ↦ (p i).rep) = U := by
  obtain ⟨v,li,span,hv⟩ := frame_of_minimumWidths U inF.1 L width
  let p (i) := Projectivization.mk K (v i) (li.ne_zero i)
  have mem (i) : v i ∈ U := span ▸ Submodule.subset_span (Set.mem_range_self i)
  have rep (i) : ∃ a : Kˣ, (a:K) • v i = (p i).rep :=
    Projectivization.exists_smul_eq_mk_rep K _ (li.ne_zero i)
  have inside (i) : (p i).rep ∈ U := by
    obtain ⟨a,h⟩ := rep i
    rw [←h]
    exact U.smul_mem _ (mem i)
  refine ⟨p,fun i ↦ ⟨inF.2 _ (inside i),?_⟩,le_antisymm
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr inside)) ?_⟩
  · rw [Projectivization.mulHeight_mk]
    exact (height_of_integralWidth (v i) (unit i) (fun j ↦ ⟨(hv i).1 j,(hv i).2 j⟩)).trans
      (by linarith [unit i])
  · rw [←span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,h⟩ := rep i
    exact (Submodule.smul_mem_iff _ a.ne_zero).mp (by rw [h]; exact Submodule.subset_span (Set.mem_range_self i))

end SharpCaps
open SharpCaps

def Claim.quarticContainedSpaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m r : ℕ), 1 ≤ m → 1 ≤ r →
    ∀ η : ℝ, 0 < η → ∃ C > (0:ℝ), ∀ F : Poly K (m+2), geoForm 4 F → ∀ D ≥ (1:ℝ),
      CardBound {U ∈ flats F r | planeHeight U ≤ D} (C * D^((m:ℝ)+η))

theorem Result.quarticContainedSpaces : Claim.quarticContainedSpaces := by
  intro K _ _ m r hm hr η hη
  let e := η/2
  have ep : 0 < e := by dsimp [e]; positivity
  let t := (m:ℝ)+e
  have tp : 0 < t := by dsimp [t]; positivity
  obtain ⟨A,ha,cover⟩ := shortSubspace_minimumWidthCover K (m+2) r hr e ep
  obtain ⟨c,hc,points⟩ := fixedHigherDegreeHypersurfaceBounds_proved K m 4 hm le_rfl e ep
  have ap := zero_lt_one.trans_le ha
  let H := c*2^t
  have hp : 0 < H := by dsimp [H]; positivity
  refine ⟨A*H^r*A^t,by positivity,?_⟩
  intro F geo D hd
  have dp := zero_lt_one.trans_le hd
  obtain ⟨s,L,size,ok,hit⟩ := cover D hd
  let S := {U ∈ flats F r | planeHeight U ≤ D}
  let X (j : Fin s) := {U ∈ S | ∀ i, 2*relMinimum U (i.val+1) ≤ L j i}
  have count (j) : CardBound (X j) (H^r*(A*D)^t) := by
    obtain ⟨unit,_,prod⟩ := ok j
    have each (i) := points F geo (2*L j i) (by linarith [unit i])
    let Y (i) := (each i).1.toFinset
    let T := Fintype.piFinset Y
    let f (p : Fin r → Point K (m+2)) := Submodule.span K (Set.range fun i ↦ (p i).rep)
    have inside : X j ⊆ f '' (T : Set _) := by
      rintro U ⟨⟨inF,_⟩,small⟩
      obtain ⟨p,hp,eq⟩ := projectiveFrame F U inF _ unit small
      exact ⟨p,Fintype.mem_piFinset.mpr (fun i ↦ (each i).1.mem_toFinset.mpr (hp i)),eq⟩
    have bound (i) : ((Y i).card:ℝ) ≤ H*(L j i)^t := by
      have h : ((Y i).card:ℝ) ≤ c*(2*L j i)^t := by
        rw [←Set.ncard_eq_toFinset_card _ (each i).1]
        exact (each i).2
      rw [Real.mul_rpow (by norm_num) (zero_le_one.trans (unit i)),←mul_assoc] at h
      exact h
    have finite := T.finite_toSet.image f
    refine ⟨finite.subset inside,?_⟩
    calc
      _ ≤ (T.card:ℝ) := Nat.cast_le.mpr <| (Set.ncard_le_ncard inside finite).trans
        ((Set.ncard_image_le T.finite_toSet).trans_eq (Set.ncard_coe_finset T))
      _ = ∏ i, ((Y i).card:ℝ) := by rw [Fintype.card_piFinset,Nat.cast_prod]
      _ ≤ ∏ i, H*(L j i)^t := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ bound i)
      _ = H^r*(∏ i, L j i)^t := by
        rw [Finset.prod_mul_distrib,Fin.prod_const,Real.finsetProd_rpow _ _ (fun i _ ↦ zero_le_one.trans (unit i))]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (unit i)) prod tp.le) (by positivity)
  refine (cardBound_of_finite_cover S X ?_ count).weaken ?_
  · rintro U ⟨mem,small⟩
    obtain ⟨j,hj⟩ := hit _ mem.1 small
    exact ⟨j,⟨mem,small⟩,fun i ↦ (hj i).2⟩
  · rw [Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ H^r*(A*D)^t)).trans_eq
    rw [Real.mul_rpow ap.le dp.le,show (m:ℝ)+η = e+t by dsimp [e,t]; ring,Real.rpow_add dp e t]
    ring

end DimensionGrowth
