/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
public import Mathlib.FieldTheory.Finite.Basic

/-! Frobenius after finite extension, acting on a single geometric
stalk. This applies also when the sheaf on the affine parameter base
is itself a higher direct image. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry

namespace DimensionGrowth.AffineEtaleStalk

variable {A K Ω R : Type} [CommRing A] [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  [Ring R] (f : A →+* K)

local notation "Φ" => geometricPoint (Ω := Ω) f

theorem pointMap_one : pointMap f (1 : Gal(Ω/K)) = 𝟙 (Φ) := by
  apply GrothendieckTopology.Point.hom_ext
  ext U x
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ x.left = x.left
  rw [Spec.map_id, Category.id_comp]

theorem pointMap_mul (g h : Gal(Ω/K)) : pointMap f (g * h) = pointMap f g ≫ pointMap f h := by
  apply GrothendieckTopology.Point.hom_ext
  ext U x
  apply Over.OverMorphism.ext
  let G := CommRingCat.ofHom g.toRingEquiv.toRingHom
  let H := CommRingCat.ofHom h.toRingEquiv.toRingHom
  change Spec.map (H ≫ G) ≫ x.left = Spec.map G ≫ Spec.map H ≫ x.left
  rw [Spec.map_comp, Category.assoc]

/-- The linear action obtained from the small étale site point. -/
def stalkAction (T : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R)) :
    Gal(Ω/K) →* Module.End R (((Φ).sheafFiber (A := ModuleCat R)).obj T) where
  toFun g := ((pointMap f g).sheafFiber.app T).hom
  map_one' := by rw [pointMap_one]; simp; rfl
  map_mul' g h := by rw [pointMap_mul]; simp; rfl

variable (E : Type) [Field E] [Fintype K] [Fintype E] [Algebra K E] [Algebra E Ω]
  [IsScalarTower K E Ω] [Algebra.IsAlgebraic K Ω] [Algebra.IsAlgebraic E Ω]

omit [IsSepClosed Ω] in
/-- Geometric Frobenius over E is the extension-degree power of the same
operator over K. Both automorphisms act at the original geometric point. -/
theorem geometricFrobenius_restrict :
    (AlgEquiv.restrictScalarsHom K) (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω)⁻¹ =
      (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹ ^ Module.finrank K E := by
  rw [map_inv, inv_pow]
  congr 1
  ext x
  change x ^ Fintype.card E = ((FiniteField.frobeniusAlgEquivOfAlgebraic K Ω) ^ Module.finrank K E) x
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ← Module.card_eq_pow_finrank]

theorem stalk_geometricFrobenius_extension
    (T : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R)) :
    stalkAction f T ((AlgEquiv.restrictScalarsHom K) (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω)⁻¹) =
      (stalkAction f T (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹) ^ Module.finrank K E := by
  rw [geometricFrobenius_restrict, map_pow]

end DimensionGrowth.AffineEtaleStalk
