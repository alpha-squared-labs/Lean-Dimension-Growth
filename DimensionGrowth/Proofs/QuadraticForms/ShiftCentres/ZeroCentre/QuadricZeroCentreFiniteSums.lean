/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreBinaryFibres
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The fixed-U, nonzero-output sum in the zero-centre coordinates of the quadric-span count in
effective rank at least ten. The binary coordinates may be evaluated in an extension, provided the
retained residue-field points inject into the geometric fibre. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k K α : Type} [Field k] [Fintype k] [Field K] [Fintype α] {N : ℕ}

def quadricZeroCentreRatios (k : Type) [Field k] [Fintype k] : Finset k := by
  classical exact Finset.univ.filter fun ρ : k ↦ ρ ≠ 0 ∧ ρ ≠ 1

def quadricZeroCentreBinarySlice (Q : Fin N → Poly K 2) (v D : Vec K N)
    (U ρ : K) (grid : α ↪ Vec K 2) (keep : α → Prop) : Finset α := by
  classical
  exact Finset.univ.filter fun z ↦ keep z ∧
    v+U • D+(U/(ρ*(1-ρ))) • (fun i ↦ eval (grid z) (Q i))=0

/-- The factor sigma is invertible for all retained ratios. This maps
the actual retained points into one of the four-point geometric fibres. -/
theorem quadricZeroCentre_binarySlice_card (Q : Fin N → Poly K 2)
    (quad : ∀ i, (Q i).IsHomogeneous 2) (rank : 2 ≤ finrank K (Submodule.span K (Set.range Q)))
    (v D : Vec K N) (U ρ : K) (nu : U ≠ 0) (nr : ρ ≠ 0) (nr' : ρ ≠ 1) (nz : v+U • D ≠ 0)
    (grid : α ↪ Vec K 2) (keep : α → Prop) :
    (quadricZeroCentreBinarySlice Q v D U ρ grid keep).card ≤ 4 := by
  classical
  let σ := U/(ρ*(1-ρ))
  have unit : σ ≠ 0 := div_ne_zero nu (mul_ne_zero nr (sub_ne_zero.mpr nr'.symm))
  let target := (-σ⁻¹) • (v+U • D)
  have nt : target ≠ 0 := smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero unit)) nz
  let T := quadricZeroCentreBinarySlice Q v D U ρ grid keep
  let X := {z : Vec K 2 | ∀ i, eval z (Q i)=target i}
  have bound : CardBound X 4 := quadricZeroCentre_nonzeroBinaryFibre Q quad rank target nt
  have sub : grid '' (T : Set α) ⊆ X := by
    rintro _ ⟨z,hz,rfl⟩
    have eq : v+U • D+σ • (fun i ↦ eval (grid z) (Q i))=0 := (Finset.mem_filter.mp hz).2.2
    have compat : σ • (fun i ↦ eval (grid z) (Q i))=-(v+U • D) := by
      rw [add_eq_zero_iff_eq_neg.mp eq,neg_neg]
    have value : (fun i ↦ eval (grid z) (Q i)) = target := by
      rw [←inv_smul_smul₀ unit (fun i ↦ eval (grid z) (Q i)),compat,smul_neg,←neg_smul]
    exact fun i ↦ congrFun value i
  have cap := (Nat.cast_le.mpr (Set.ncard_le_ncard sub bound.1)).trans bound.2
  rw [Set.ncard_image_of_injective _ grid.injective,Set.ncard_coe_finset] at cap
  exact_mod_cast cap

def quadricZeroCentreResidual (ι : k →+* K) (Q : Fin N → Poly K 2)
    (v D : Vec K N) (U : k) (grid : k → α ↪ Vec K 2)
    (keep : k → α → Prop) (weight : k → α → ℂ) : ℂ :=
  ∑ ρ ∈ quadricZeroCentreRatios k,
    ∑ z ∈ quadricZeroCentreBinarySlice Q v D (ι U) (ι ρ) (grid ρ) (keep ρ), weight ρ z

/-- After summing the ratio and the two binary coordinates there are
at most 4q terms of absolute value at most one, independently of the
normal mask and of any additional phase. -/
theorem quadricZeroCentre_residual_bound (ι : k →+* K) (Q : Fin N → Poly K 2)
    (quad : ∀ i, (Q i).IsHomogeneous 2) (rank : 2 ≤ finrank K (Submodule.span K (Set.range Q)))
    (v D : Vec K N) (U : k) (nu : U ≠ 0) (nz : v+ι U • D ≠ 0)
    (grid : k → α ↪ Vec K 2) (keep : k → α → Prop) (weight : k → α → ℂ)
    (bounded : ∀ ρ z, ‖weight ρ z‖ ≤ 1) :
    ‖quadricZeroCentreResidual ι Q v D U grid keep weight‖ ≤ 4*(Fintype.card k:ℝ) := by
  classical
  let T (ρ : k) := quadricZeroCentreBinarySlice Q v D (ι U) (ι ρ) (grid ρ) (keep ρ)
  have oneRatio (ρ : k) (hρ : ρ ∈ quadricZeroCentreRatios k) :
      ‖∑ z ∈ T ρ, weight ρ z‖ ≤ 4 := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
    have cap := quadricZeroCentre_binarySlice_card Q quad rank v D (ι U) (ι ρ)
      (by simpa using nu) (by simpa using n0) (by simpa only [←map_one ι,ι.injective.ne_iff] using n1)
      nz (grid ρ) (keep ρ)
    calc
      _ ≤ ∑ z ∈ T ρ, ‖weight ρ z‖ := norm_sum_le ..
      _ ≤ ∑ _z ∈ T ρ, (1:ℝ) := Finset.sum_le_sum fun z _ ↦ bounded ρ z
      _ = ((T ρ).card:ℝ) := by simp
      _ ≤ 4 := by exact_mod_cast cap
  calc
    _ ≤ ∑ ρ ∈ quadricZeroCentreRatios k, ‖∑ z ∈ T ρ, weight ρ z‖ := norm_sum_le ..
    _ ≤ ∑ _ρ ∈ quadricZeroCentreRatios k, (4:ℝ) := Finset.sum_le_sum oneRatio
    _ = 4*((quadricZeroCentreRatios k).card:ℝ) := by simp [mul_comm]
    _ ≤ 4*(Fintype.card k:ℝ) := by gcongr; exact Finset.card_le_univ _

/-- If two distinct values of U meet the output subspace, then both
the base point and the direction of their affine line belong to it. -/
theorem quadricZeroCentre_twoScalars_in_output (W : Submodule K (Vec K N)) (v D : Vec K N)
    {u t : K} (distinct : u ≠ t) (first : v+u • D ∈ W) (second : v+t • D ∈ W) :
    v ∈ W ∧ D ∈ W := by
  have dif : (u-t) • D ∈ W := by
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using W.sub_mem first second
  have dir : D ∈ W := by
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr distinct)] using W.smul_mem (u-t)⁻¹ dif
  exact ⟨by simpa using W.sub_mem first (W.smul_mem u dir),dir⟩

end DimensionGrowth
