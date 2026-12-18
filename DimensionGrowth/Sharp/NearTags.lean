/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NearCentres
import Mathlib.Tactic

/-! Multiplicity of a short difference and a projected starting point. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {B R M : ℝ}
  {C U : Submodule K (Vec K n)} {S T : Set (Vec K n)}

def thin (U : Submodule K (Vec K n)) (j : ℕ) (S : Set (Vec K n)) :=
  ∀ a ∈ S, ∃ W : Submodule K (Vec K n), finrank K W ≤ j ∧
    ∀ x ∈ S, x-a ∈ U → x-a ∈ W

theorem countByImage {j : ℕ} (hr : 0 < R) (le : R ≤ B) (box : S ⊆ integralBox K n B)
    (small : thin U j S) (sub : U ≤ C) (centred : T ⊆ S) (sep : separated C R T)
    (imgs : CardBound (U.mkQ '' T) M) :
    CardBound T (M*(packConst K n*(B/R)^j)) := by
  have bp := hr.trans_le le
  have pc := packPos K n
  let fibres (q : U.mkQ '' T) := {x ∈ T | U.mkQ x = q.val}
  refine cardBound_of_set_cover imgs T fibres
    (fun x hx ↦ ⟨⟨_,x,hx,rfl⟩,hx,rfl⟩) (by positivity) ?_
  intro q
  obtain ⟨a,ha,eq⟩ := q.property
  obtain ⟨W,rk,hw⟩ := small a (centred ha)
  have same (x) (hx : x ∈ fibres q) : x-a ∈ U :=
    (Submodule.Quotient.eq U).mp (hx.2.trans eq.symm)
  have dir (x) (hx : x ∈ fibres q) (y) (hy : y ∈ fibres q) : x-y ∈ W := by
    simpa using W.sub_mem (hw x (centred hx.1) (same x hx)) (hw y (centred hy.1) (same y hy))
  have apart (x) (hx : x ∈ fibres q) (y) (hy : y ∈ fibres q) :=
    sep x hx.1 y hy.1 (sub ((Submodule.Quotient.eq U).mp (hx.2.trans hy.2.symm)))
  exact (packing (S:=fibres q) W hr le (fun _ h ↦ box (centred h.1)) dir apart).weaken
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div hr).mpr le) rk) pc.le)

def origins (S : Set (Vec K n)) (h : Vec K n) := {x ∈ S | x+h ∈ S}

def imageLimit (S : Set (Vec K n)) (A : Submodule K (Vec K n)) (R B η c : ℝ) :=
  let U := integralBoxSpan A R
  ∀ h ∈ A, h ∈ integralBox K n R → h ≠ 0 →
    CardBound (U.mkQ '' origins S h) (c*(planeHeight U*B^((n:ℝ)-finrank K U-2+η)))

def targets (S T : Set (Vec K n)) (A : Submodule K (Vec K n)) (R : ℝ) :=
  {x ∈ S | ∃ y ∈ T, x-y ∈ A ∧ x-y ∈ integralBox K n R ∧ x ≠ y}

theorem tag {j : ℕ} (hr : 0 < R) (le : R ≤ B) (box : S ⊆ integralBox K n B)
    (small : thin U j S) (sub : U ≤ C) (centred : T ⊆ S) (sep : separated C R T)
    (h : Vec K n) (imgs : CardBound (U.mkQ '' origins S h) M) :
    CardBound {x ∈ S | x-h ∈ T} (M*(packConst K n*(B/R)^j)) := by
  let Y := {y ∈ T | y+h ∈ S}
  have inT : Y ⊆ T := fun _ e ↦ e.1
  have start : Y ⊆ origins S h := fun _ e ↦ ⟨centred e.1,e.2⟩
  have count := countByImage hr le box small sub (inT.trans centred)
    (fun x hx y hy ↦ sep x hx.1 y hy.1) (imgs.subset (Set.image_mono start))
  let f (y : Vec K n) := y+h
  have out : CardBound (f '' Y) (M*(packConst K n*(B/R)^j)) :=
    ⟨count.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le count.1)).trans count.2⟩
  exact out.subset fun x hx ↦ ⟨x-h,⟨hx.2,by simpa using hx.1⟩,sub_add_cancel ..⟩

end DimensionGrowth.SharpNear
