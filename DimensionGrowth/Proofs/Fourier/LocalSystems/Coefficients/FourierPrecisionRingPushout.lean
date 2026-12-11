/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientFieldEnlargement
public import Mathlib.Algebra.Category.Ring.Constructions

/-! The finite coefficient ring square for change of integer field and
reduction to any lower precision is a pushout of commutative rings. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] padicIntAlgebraOfRat
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} (EF : E ≤ F) {s t : ℕ} (st : s ≤ t)
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "O" K:arg => integralClosure ℤ_[2] K
local notation "J" K:arg n:arg => (Ideal.span ({2} : Set (O K)))^((n:ℕ)+1)
local notation "d" K:arg => extensionIntegerReduce K st
local notation "i" n:arg => extensionLevelInclusion EF n

/-- At arbitrary positive precisions the integer coefficient square for
field enlargement is cocartesian, including ramified extensions. -/
theorem extensionLevelInclusion_ringPushout : IsPushout (CommRingCat.ofHom (d E)) (CommRingCat.ofHom (i t))
    (CommRingCat.ofHom (i s)) (CommRingCat.ofHom (d F)) := by
  have sq : CommRingCat.ofHom (d E) ≫ CommRingCat.ofHom (i s) = CommRingCat.ofHom (i t) ≫ CommRingCat.ofHom (d F) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z ↦ (extensionLevelInclusion_reduce EF st z).symm
  refine ⟨⟨sq⟩,⟨PushoutCocone.isColimitAux' _ (fun c ↦ ?_)⟩⟩
  have zE : (2 : A E s)^(s+1) = 0 := by
    have mem : (2 : O E)^(s+1) ∈ J E s := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.subset_span (Set.mem_singleton _)
    simpa only [map_pow,map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr mem
  have zC : (2 : c.pt)^(s+1) = 0 := by simpa only [map_pow,map_ofNat,map_zero] using congrArg c.inl.hom zE
  let b := c.inr.hom.comp (Ideal.Quotient.mk (J F t))
  let l : A F s →+* c.pt := Ideal.Quotient.lift (J F s) b (by
    intro y hy
    change y ∈ RingHom.ker b
    rw [Ideal.span_singleton_pow] at hy
    apply (Ideal.span_le.mpr (fun z hz ↦ ?_) : Ideal.span {(2 : O F)^(s+1)} ≤ RingHom.ker b) hy
    rcases hz with rfl
    exact (map_pow b _ _).trans (by rw [map_ofNat,zC]))
  have facR (z : A F t) : l ((d F) z) = c.inr.hom z := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  refine ⟨CommRingCat.ofHom l,?_,?_,?_⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨z,rfl⟩ := (Ideal.Quotient.factor_surjective _ : Function.Surjective (d E)) z
    change l ((i s) ((d E) z)) = c.inl.hom ((d E) z)
    rw [← extensionLevelInclusion_reduce EF st z,facR]
    exact (congrArg (fun h ↦ (CommRingCat.Hom.hom h) z) c.condition).symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  · intro f _ hf
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨z,rfl⟩ := (Ideal.Quotient.factor_surjective _ : Function.Surjective (d F)) z
    change f.hom ((d F) z) = l ((d F) z)
    rw [facR]
    exact congrArg (fun h ↦ (CommRingCat.Hom.hom h) z) hf

end DimensionGrowth.Fourier
