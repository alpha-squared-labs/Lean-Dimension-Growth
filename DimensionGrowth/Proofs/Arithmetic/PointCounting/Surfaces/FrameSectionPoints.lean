/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Applying a projective surface count in a minimum frame to the
original points of a short section, including counts on a subset. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] {n r : ℕ}

def framePoint {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U) (q : linearPoints U) : Point K r :=
  Projectivization.mk K (b.equivFun ⟨q.val.rep, q.property⟩)
    (b.equivFun.map_ne_zero_iff.mpr (fun h ↦ q.val.rep_ne_zero (congrArg Subtype.val h)))

theorem framePoint_injective {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U) :
    Function.Injective (framePoint b) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ eq
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp eq
  have scale : s • (⟨q.rep, hq⟩ : U) = ⟨p.rep, hp⟩ :=
    b.equivFun.injective ((b.equivFun.map_smul s _).trans hs)
  exact Subtype.ext ((p.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    ⟨s, congrArg Subtype.val scale⟩)).trans q.mk_rep)

def frameEmbedding {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U) : Vec K r →ₗ[K] Vec K n :=
  U.subtype.comp b.equivFun.symm.toLinearMap

theorem frameEmbedding_injective {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U) :
    Function.Injective (frameEmbedding b) := U.subtype_injective.comp b.equivFun.symm.injective

theorem framePoint_mem_subspace {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U)
    (q : linearPoints U) (W : Submodule K (Vec K r)) :
    framePoint b q ∈ linearPoints W ↔ q.val ∈ linearPoints (W.map (frameEmbedding b)) := by
  let x : U := ⟨q.val.rep, q.property⟩
  let y := b.equivFun x
  have nz : y ≠ 0 := b.equivFun.map_ne_zero_iff.mpr (fun h ↦ q.val.rep_ne_zero (congrArg Subtype.val h))
  obtain ⟨a, eq⟩ := Projectivization.exists_smul_eq_mk_rep K y nz
  have lift : frameEmbedding b y = q.val.rep := by simp [frameEmbedding, y, x]
  change (Projectivization.mk K y nz).rep ∈ W ↔ q.val.rep ∈ W.map (frameEmbedding b)
  rw [← eq, Units.smul_def, W.smul_mem_iff a.ne_zero, ← lift]
  constructor
  · exact fun h ↦ ⟨y,h,rfl⟩
  · rintro ⟨z,hz,eq⟩
    exact (frameEmbedding_injective b eq) ▸ hz

theorem framePoint_mem_section {U : Submodule K (Vec K n)} (b : Basis (Fin r) K U)
    (q : linearPoints U) {F : Poly K n} {δ : ℕ} (hom : F.IsHomogeneous δ) (zero : q.val ∈ hypersurface F) :
    framePoint b q ∈ hypersurface (linearPullback (frameEmbedding b) F) := by
  let x : U := ⟨q.val.rep, q.property⟩
  let y := b.equivFun x
  let G := linearPullback (frameEmbedding b) F
  have nz : y ≠ 0 := b.equivFun.map_ne_zero_iff.mpr (fun h ↦ q.val.rep_ne_zero (congrArg Subtype.val h))
  have val : eval y G = 0 := (eval_linearPullback _ _ _).trans (by
    simpa only [y, x, frameEmbedding, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.subtype_apply] using (show eval q.val.rep F = 0 from zero))
  obtain ⟨a, eq⟩ := Projectivization.exists_smul_eq_mk_rep K y nz
  change eval (Projectivization.mk K y nz).rep G = 0
  rw [← eq, Units.smul_def, (homogeneous_linearPullback _ hom).eval_smul, val, mul_zero]

/-- Transfer a count in a specified basis using its original point-height
inequality. This allows the basis to depend on the section equation. -/
theorem frameSection_count_of_height [NumberField K] {U : Submodule K (Vec K n)}
    (b : Basis (Fin r) K U) {C : ℝ} (pos : 0 < C) (hj : 0 < relMinimum U 1)
    (height : ∀ (x : Point K n) (hx : x ∈ linearPoints U),
      Height.mulHeight (b.equivFun ⟨x.rep, hx⟩) ≤ C*x.mulHeight/relMinimum U 1)
    (F : Poly K n) {δ : ℕ} (hom : F.IsHomogeneous δ) (T : Set (Point K r)) (B H : ℝ)
    (target : CardBound (atHeight (hypersurface (linearPullback (frameEmbedding b) F) ∩ T)
      (C*B/relMinimum U 1)) H) :
    CardBound (atHeight {q ∈ hypersurface F | ∃ h : q ∈ linearPoints U, framePoint b ⟨q, h⟩ ∈ T} B) H := by
  let S := atHeight {q ∈ hypersurface F | ∃ h : q ∈ linearPoints U, framePoint b ⟨q,h⟩ ∈ T} B
  let Y := atHeight (hypersurface (linearPullback (frameEmbedding b) F) ∩ T) (C*B/relMinimum U 1)
  let lift (q : S) : linearPoints U := ⟨q.val, q.property.1.2.choose⟩
  let f (q : S) : Y := ⟨framePoint b (lift q), ⟨framePoint_mem_section b _ hom q.property.1.1,
    q.property.1.2.choose_spec⟩, by
      change (Projectivization.mk K _ _).mulHeight ≤ _
      rw [Projectivization.mulHeight_mk]
      exact (height q.val (lift q).property).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left q.property.2 pos.le) hj.le)⟩
  have inj : Function.Injective f := fun p q eq ↦ Subtype.ext (congrArg
    (fun v : linearPoints U ↦ v.val) (framePoint_injective b (congrArg Subtype.val eq)))
  have : Finite Y := target.1.to_subtype
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at le
  exact ⟨atHeight_finite _ _, (Nat.cast_le.mpr le).trans target.2⟩

/-- The same basis and constant transfer all restricted point counts. -/
theorem minimumFrame_sectionTransfer (K : Type) [Field K] [NumberField K] (n r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Submodule K (Vec K n)), finrank K U = r →
      ∃ b : Basis (Fin r) K U, (∀ i, (b i : Vec K n) ∈ integralBox K n (2*relMinimum U (i.val+1))) ∧
        ∀ (F : Poly K n) (δ : ℕ), F.IsHomogeneous δ → ∀ (T : Set (Point K r)) (B H : ℝ),
        CardBound (atHeight (hypersurface (linearPullback (frameEmbedding b) F) ∩ T)
          (C*B/relMinimum U 1)) H →
        CardBound (atHeight {q ∈ hypersurface F | ∃ h : q ∈ linearPoints U, framePoint b ⟨q, h⟩ ∈ T} B) H := by
  obtain ⟨C, pos, basis⟩ := minimumFrame_coordinateHeight K n r hr
  refine ⟨C, pos, ?_⟩
  intro U dim
  obtain ⟨b, box, height⟩ := basis U dim
  have hj := zero_lt_one.trans_le (relMinimum_one_le U (by decide : 1 ≤ 1) (by omega))
  exact ⟨b, box, fun F _ hom ↦ frameSection_count_of_height b pos hj height F hom⟩

end DimensionGrowth
