/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricExceptionalRadicalOutputs
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The two exceptional factors have the same hyperplane section
inside H. The common square output detects every other normal span. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem quadricRadical_factor_contains_flagSpan {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    {n r r' : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S H A' S' : Submodule k (Vec k n)} (flag : normalFlag F A S H r)
    (width : finrank k S + 3 = n) (radical : finrank k A = 3)
    (J : Submodule k (Vec k n)) (jdim : finrank k J + 1 = n)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar F a) = 0) (other : normalFlag F A' S' H r') :
    S' ≤ J := by
  have proper : J ≠ ⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at jdim; omega
  obtain ⟨l,nl,sub⟩ := J.exists_le_ker_of_lt_top proper.lt_top
  have dk := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  rw [finrank_fin_fun] at dk
  have ker : J = l.ker := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  let w := (dotProductEquiv k (Fin n)).symm l
  have nw : w ≠ 0 := (dotProductEquiv k _).symm.map_ne_zero_iff.mpr nl
  have coord : dotProductEquiv k (Fin n) w = l := (dotProductEquiv k _).apply_symm_apply l
  have val (x : Vec k n) : w ⬝ᵥ x = l x := DFunLike.congr_fun coord x
  have many := quadricRadical_commonFactor_fullOutputs hom full flag width radical w nw
    (fun a ha x hx ↦ factor a ha x (ker ▸ (show l x = 0 from (val x).symm.trans hx)))
  dsimp only at many
  rw [coord] at many
  obtain ⟨a,ha,square⟩ := many.2 l many.1
  intro x hx
  rw [ker]
  exact mul_self_eq_zero.mp ((square x).symm.trans (normalFlag_sectionTangents other hx (flag.2.1 (flag.1 ha))))

/-- For two distinct exceptional spans of the same codimension, their
sum equals the trace in H of either common-factor hyperplane. This
also applies after geometric base change to an odd residue field. -/
theorem quadricRadical_factor_sameSection {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S H A' S' : Submodule k (Vec k n)} (flag : normalFlag F A S H 4) (other : normalFlag F A' S' H 4)
    (width : finrank k S + 3 = n) (width' : finrank k S' + 3 = n)
    (radical : finrank k A = 3) (radical' : finrank k A' = 3) (different : S ≠ S')
    (J J' : Submodule k (Vec k n)) (jdim : finrank k J + 1 = n) (jdim' : finrank k J' + 1 = n)
    (off : J ≠ H) (off' : J' ≠ H)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar F a) = 0)
    (factor' : ∀ a ∈ A', ∀ x ∈ J', eval x (polar F a) = 0) :
    J ⊓ H = S ⊔ S' ∧ J' ⊓ H = S ⊔ S' := by
  have dh := flag.2.2.1
  have greater : S < S ⊔ S' := lt_of_le_of_ne le_sup_left (fun eq ↦ different
    (Submodule.eq_of_le_of_finrank_eq (show S' ≤ S from eq ▸ le_sup_right) (by omega)).symm)
  have big := Submodule.finrank_lt_finrank_of_lt greater
  have inH : S ⊔ S' ≤ H := sup_le flag.2.1 other.2.1
  have exactTrace (W : Submodule k (Vec k n)) (wd : finrank k W+1=n) (ne : W≠H)
      (cover : S ⊔ S' ≤ W) : W ⊓ H = S ⊔ S' := by
    have less : W ⊓ H < H := lt_of_le_of_ne inf_le_right (fun eq ↦ ne
      (Submodule.eq_of_le_of_finrank_eq (show H ≤ W from eq ▸ inf_le_left) (by omega)).symm)
    have upper := Submodule.finrank_lt_finrank_of_lt less
    exact (Submodule.eq_of_le_of_finrank_le (le_inf cover inH) (by omega)).symm
  have left {B T : Submodule k (Vec k n)} (f : normalFlag F B T H 4) : T ≤ J :=
    quadricRadical_factor_contains_flagSpan hom full flag width radical J jdim factor f
  have right {B T : Submodule k (Vec k n)} (f : normalFlag F B T H 4) : T ≤ J' :=
    quadricRadical_factor_contains_flagSpan hom full other width' radical' J' jdim' factor' f
  exact ⟨exactTrace J jdim off (sup_le (left flag) (left other)),
    exactTrace J' jdim' off' (sup_le (right flag) (right other))⟩

end DimensionGrowth
