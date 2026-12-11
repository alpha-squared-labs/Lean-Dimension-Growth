/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilProjectiveCoordinateComparison

/-! Affine chart transition for unit-related homogeneous vectors over
arbitrary test rings. In particular both variables may be inverted in an
overlap coordinate ring before imposing the Artin–Schreier equation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B)

abbrev affineCoordinatesOfValues {σ : Type} (v : σ → B) : Spec (.of B) ⟶ AffineSpace σ (Spec (.of R)) :=
  Spec.map (CommRingCat.ofHom (eval₂Hom φ v)) ≫ (AffineSpace.SpecIso σ (.of R)).inv

theorem affineCoordinatesOfValues_over {σ : Type} (v : σ → B) :
    affineCoordinatesOfValues φ v ≫ (AffineSpace σ (Spec (.of R)) ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom φ) := by
  rw [affineCoordinatesOfValues,Category.assoc,AffineSpace.SpecIso_inv_over,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact eval₂Hom_C φ v r

theorem affineCoordinatesOfValues_coord {σ : Type} (v : σ → B) (k : σ) :
    (affineCoordinatesOfValues φ v).appTop (AffineSpace.coord (Spec (.of R)) k) = (Scheme.ΓSpecIso (.of B)).inv (v k) := by
  rw [affineCoordinatesOfValues,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.SpecIso_inv_appTop_coord]
  change ((Scheme.ΓSpecIso (.of (MvPolynomial σ R))).inv ≫ (Spec.map (CommRingCat.ofHom (eval₂Hom φ v))).appTop) (X k) = _
  rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
  exact congrArg (fun b : B ↦ (Scheme.ΓSpecIso (.of B)).inv b) (eval₂Hom_X' φ v k)

private theorem normalized_map {σ : Type} {n : ℕ} (i : Fin (n+1)) (e : σ ≃ {l : Fin (n+1) // l ≠ i}) (v : σ → B) (l : Fin (n+1)) :
    (Scheme.ΓSpecIso (.of B)).inv (normalizedProjectiveVector i e v l) =
      normalizedProjectiveVector i e (fun k ↦ (Scheme.ΓSpecIso (.of B)).inv (v k)) l := by
  by_cases h : l = i <;> simp [normalizedProjectiveVector,h]

/-- A projective chart transition specified as an identity of normalized
homogeneous coordinates in the test ring. -/
theorem affinePivotTransition {n : ℕ} {σ τ : Type} (i j : Fin (n+1)) (e : σ ≃ {l : Fin (n+1) // l ≠ i})
    (e' : τ ≃ {l : Fin (n+1) // l ≠ j}) (v : σ → B) (w : τ → B) (u : Bˣ)
    (transition : ∀ l, normalizedProjectiveVector i e v l = (u : B) * normalizedProjectiveVector j e' w l) :
    affineCoordinatesOfValues φ v ≫ projectiveSpaceOver.affineChart n i e (Spec (.of R)) =
      affineCoordinatesOfValues φ w ≫ projectiveSpaceOver.affineChart n j e' (Spec (.of R)) := by
  let γ := (Scheme.ΓSpecIso (.of B)).inv.hom
  apply projectiveChangePivot i e j e' _ _ ((affineCoordinatesOfValues_over φ v).trans (affineCoordinatesOfValues_over φ w).symm)
    (Units.map γ.toMonoidHom u)
  intro l
  simp only [affineCoordinatesOfValues_coord]
  rw [← normalized_map,← normalized_map,transition,map_mul]
  rfl

end DimensionGrowth.WeilDeformation
