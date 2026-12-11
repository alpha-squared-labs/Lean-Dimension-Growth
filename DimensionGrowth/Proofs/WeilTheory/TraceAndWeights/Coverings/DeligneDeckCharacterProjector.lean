/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseDeckTrace
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Trace

/-! Character projection for a finite deck action commuting with Frobenius.
The weighted trace identity holds without semisimplicity of Frobenius. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (χ : G →* ℂ)

def characterTwist : Representation ℂ G V where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by ext x; simp [smul_smul,mul_comm (χ g) (χ h)]

variable (T : End ℂ V) (comm : ∀ g, T ∘ₗ ρ g = ρ g ∘ₗ T)
local notation "σ" => characterTwist ρ χ

omit [Fintype G] in
include comm in
theorem invariantCharacter_stable : (σ).invariants ≤ (σ).invariants.comap T := by
  intro v hv g
  have inv : χ g • (ρ g) v = v := hv g
  change χ g • (ρ g) (T v) = T v
  rw [← show T ((ρ g) v) = (ρ g) (T v) from LinearMap.congr_fun (comm g) v,← T.map_smul,inv]

include comm in
def characterFrobenius : End ℂ (σ).invariants :=
  T.restrict (invariantCharacter_stable ρ χ T comm)

/-- The trace on the character subspace is the normalized sum of the traces
of translated Frobenius on the whole space. Here ρ acts by the inverse deck
transformation when points satisfy Fr(x)=g·x. -/
theorem characterFrobenius_trace [FiniteDimensional ℂ V] :
    ∑ g : G, χ g * LinearMap.trace ℂ V (ρ g ∘ₗ T) =
      (Fintype.card G : ℂ) * LinearMap.trace ℂ (σ).invariants (characterFrobenius ρ χ T comm) := by
  let : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  let av := (σ).isProj_averageMap
  let q := av.codRestrict
  let h := (σ).invariants.subtype
  have a : q ∘ₗ (T ∘ₗ h) = characterFrobenius ρ χ T comm := by
    ext v
    exact congrArg Subtype.val (av.codRestrict_apply_cod ((characterFrobenius ρ χ T comm) v))
  have equal : LinearMap.trace ℂ V ((σ).averageMap ∘ₗ T) =
      LinearMap.trace ℂ (σ).invariants (characterFrobenius ρ χ T comm) := by
    rw [← a,← LinearMap.trace_comp_comm' (q) (T ∘ₗ h),LinearMap.comp_assoc,
      show h ∘ₗ q = (σ).averageMap from av.subtype_comp_codRestrict,LinearMap.trace_comp_comm']
  have form : (σ).averageMap = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g • ρ g := by
    simp [Representation.averageMap,GroupAlgebra.average,_root_.map_sum,characterTwist]
  rw [← equal,form]
  change _ = _ * LinearMap.trace ℂ V ((_ • ∑ g : G, χ g • ρ g) * T)
  rw [smul_mul_assoc,Finset.sum_mul,map_smul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
  rfl

end DimensionGrowth.Deligne
