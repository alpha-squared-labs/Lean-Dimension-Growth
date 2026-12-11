/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrderRationalization
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.Module

/-! A finite-dimensional rationalization of an integral module has a
finitely generated integral submodule containing a prime-power multiple
of each element. The integral module may have torsion. -/
public noncomputable section
open Submodule Set
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ℓ : ℕ} [Fact ℓ.Prime] {M V : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    [AddCommGroup V] [Module ℤ_[ℓ] V] [Module ℚ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    (f : M →ₗ[ℤ_[ℓ]] V) [IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) f]
local notation "O" => ℤ_[ℓ]
local notation "K" => ℚ_[ℓ]
local notation "denoms" => nonZeroDivisors ℤ_[ℓ]

private theorem primePower_mem_of_multiple (L : Submodule (O) M) (x : M) (s : (denoms))
    (inside : (s:(O)) • x ∈ L) : ∃ n : ℕ, (ℓ:(O))^n • x ∈ L := by
  have nz : (s:(O)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  let u := PadicInt.unitCoeff nz
  have h := L.smul_mem (↑u⁻¹ : (O)) inside
  rw [smul_smul,PadicInt.unitCoeff_spec nz,←mul_assoc] at h
  exact ⟨_,by simpa only [u,Units.inv_mul,one_mul] using h⟩

include f in
/-- Clearing all denominators is possible inside one finitely generated
integral submodule. The exponent can depend on the element, including
when it must also kill torsion in the original module. -/
theorem finiteRationalStalk_integralGenerators [Module.Finite (K) V] :
    ∃ (r : ℕ) (v : Fin r → M), ∀ x : M, ∃ n : ℕ,
      (ℓ:(O))^n • x ∈ span (O) (range v) := by
  classical
  have full : span (K) (range f) = ⊤ := by
    have h := localized'_top (K) (denoms) f
    rw [localized'_eq_span] at h
    change span (K) (f '' univ) = ⊤ at h
    rwa [image_univ] at h
  obtain ⟨t,sub,ht⟩ := (fg_span_iff_fg_span_finset_subset (R:=(K)) (range f)).mp (full ▸ Module.Finite.fg_top)
  choose lift hl using fun i : t ↦ sub i.property
  let v (i : Fin t.card) := lift ((Fintype.equivFin t).symm (Fin.cast (by simp) i))
  have vr : f '' range v = (t : Set V) := by
    ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact (hl _).symm ▸ Subtype.coe_prop _
    · intro hy
      let i : t := ⟨y,hy⟩
      refine ⟨lift i,⟨Fin.cast (by simp) (Fintype.equivFin t i),?_⟩,hl i⟩
      simp [v]
  let L := span (O) (range v)
  have loc : L.localized' (K) (denoms) f = ⊤ := by
    dsimp only [L]
    rw [localized'_span,vr,←ht,full]
  refine ⟨_,v,fun x ↦ ?_⟩
  have hx : f x ∈ L.localized' (K) (denoms) f := loc ▸ mem_top
  obtain ⟨y,hy,s,eq⟩ := (mem_localized' (K) (denoms) f L _).mp hx
  have he : f y = f ((s:(O)) • x) := (IsLocalizedModule.mk'_eq_iff.mp eq).trans (f.map_smul _ _).symm
  obtain ⟨d,hd⟩ := IsLocalizedModule.exists_of_eq (S := (denoms)) he
  apply primePower_mem_of_multiple L x (d*s)
  change ((d:(O)) * (s:(O))) • x ∈ L
  rw [mul_smul]
  exact hd ▸ L.smul_mem (d:(O)) hy

end DimensionGrowth
