/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictParameterProjection
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalSchemeComparison

/-! The affine geometric fibre of the original strict germ, with its map
to the geometric fibre of the original affine chart. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles

variable (D Ω R A : Type) [CommRing D] [CommRing Ω] [CommRing R] [CommRing A]
  [Algebra D Ω] [Algebra D R] [Algebra R A] [Algebra D A] [IsScalarTower D R A]

/-- Map of the original affine geometric fibres over the extended constants. -/
def affineBaseChangeMap : Ω ⊗[D] R →ₐ[Ω] Ω ⊗[D] A :=
  Algebra.TensorProduct.map (AlgHom.id Ω Ω) (IsScalarTower.toAlgHom D R A)

/-- The tensor-product square on affine spectra is Cartesian over the
original affine chart. Both projection maps are the actual coordinate maps. -/
theorem affineBaseChangeMap_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (affineBaseChangeMap D Ω R A).toRingHom))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D) (A := Ω) (B := A)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D) (A := Ω) (B := R)).toRingHom))
      (Spec.algebraMap R A) := by
  apply IsPullback.of_right (h₁₂ := Spec.algebraMap Ω (Ω ⊗[D] R)) (h₂₂ := Spec.algebraMap D R)
    (v₁₃ := Spec.algebraMap D Ω)
  · have top : Spec.map (CommRingCat.ofHom (affineBaseChangeMap D Ω R A).toRingHom) ≫ Spec.algebraMap Ω _ =
        Spec.algebraMap Ω (Ω ⊗[D] A) := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext u
      exact (affineBaseChangeMap D Ω R A).commutes u
    have bottom : Spec.algebraMap R A ≫ Spec.algebraMap D R = Spec.algebraMap D A := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext d
      exact (IsScalarTower.algebraMap_apply D R A d).symm
    rw [top, bottom]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D Ω A)
  · rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    rfl
  · exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D Ω R)

variable (T : Type) [CommRing T] [Algebra D T] [Algebra R T] [Algebra A T]
  [IsScalarTower D A T] [IsScalarTower D R T] [IsScalarTower R A T]

theorem affineBaseChangeMap_comp :
    (affineBaseChangeMap D Ω A T).toRingHom.comp (affineBaseChangeMap D Ω R A).toRingHom =
      (affineBaseChangeMap D Ω R T).toRingHom := by
  apply RingHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u r => exact congrArg (fun v : T ↦ u ⊗ₜ[D] v) (IsScalarTower.algebraMap_apply R A T r).symm

end DimensionGrowth.EtaleNearbyCycles
