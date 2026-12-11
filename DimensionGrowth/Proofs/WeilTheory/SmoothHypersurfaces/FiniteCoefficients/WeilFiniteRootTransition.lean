/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBiprojectiveBoundary
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffinePivotTransition

/-! Changing the spatial pivot on the finite-root chart preserves the
morphism to the actual projective line over projective space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R B : Type} [CommRing R] [CommRing B] {n : ℕ} (φ : R →+* B)
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver n (S₀)
local notation "T₀" => Poly R n

def finiteRootTestMap (x : Vec B n) (y : B) : Poly (Poly R n) 1 →+* B :=
  eval₂Hom (eval₂Hom φ x) (fun _ ↦ y)

local notation "spaceChart" i:arg => affineProjectiveCoordinates n i (finSuccAboveEquiv i) R
local notation "spacePoint" v:arg i:arg => affineCoordinatesOfValues φ v ≫ projectiveSpaceOver.affineChart n i (finSuccAboveEquiv i) (S₀)
local notation "productPoint" v:arg y:arg i:arg => Spec.map (CommRingCat.ofHom (finiteRootTestMap φ v y)) ≫ biprojectiveChart R n i 0

/-- The underlying spatial chart changes by a common unit, while the
root remains in the fixed finite affine line chart. -/
theorem finiteRootTestMap_transition (i l : Fin (n+1)) (v w : Vec B n) (y : B) (u : Bˣ)
    (ratio : ∀ s, normalizedProjectiveVector i (finSuccAboveEquiv i) v s =
      (u : B) * normalizedProjectiveVector l (finSuccAboveEquiv l) w s) :
    (productPoint v y i) = (productPoint w y l) := by
  let h (x : Vec B n) (b : Fin (n+1)) := affineCoordinatesOfValues (eval₂Hom φ x) (fun _ : Fin 1 ↦ y) ≫
    AffineSpace.map (Fin 1) (spaceChart b)
  let root := projectiveSpaceOver.affineChart 1 (0:Fin 2) (finSuccAboveEquiv 0) (P₀)
  change h v i ≫ root = h w l ≫ root
  apply congrArg (· ≫ root)
  apply AffineSpace.hom_ext
  · have base (x : Vec B n) (b : Fin (n+1)) : h x b ≫ (AffineSpace (Fin 1) (P₀) ↘ (P₀)) = spacePoint x b := by
      dsimp only [h]
      rw [Category.assoc,AffineSpace.map_over,← Category.assoc,affineCoordinatesOfValues_over]
      rfl
    rw [base,base]
    exact affinePivotTransition φ i l (finSuccAboveEquiv i) (finSuccAboveEquiv l) v w u ratio
  · intro k
    have coords (x : Vec B n) (b : Fin (n+1)) : (h x b).appTop (AffineSpace.coord (P₀) k) = (Scheme.ΓSpecIso (.of B)).inv y := by
      change (affineCoordinatesOfValues (eval₂Hom φ x) (fun _ : Fin 1 ↦ y) ≫ _).appTop _ = _
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.map_appTop_coord]
      exact affineCoordinatesOfValues_coord (eval₂Hom φ x) (fun _ : Fin 1 ↦ y) k
    exact (coords v i).trans (coords w l).symm

private theorem pivotInsert {a : Fin (n+1)} (v : Vec B n) : normalizedProjectiveVector a (finSuccAboveEquiv a) v = a.insertNth 1 v := by
  funext l
  obtain rfl | ⟨b,rfl⟩ := Fin.eq_self_or_eq_succAbove a l
  · simp [normalizedProjectiveVector]
  · rw [Fin.insertNth_apply_succAbove]
    change normalizedProjectiveVector a (finSuccAboveEquiv a) v ((finSuccAboveEquiv a) b).val = v b
    simp [normalizedProjectiveVector,((finSuccAboveEquiv a) b).property]

private theorem insertSuccPivot {m : ℕ} (a : Fin (m+1)) (z : B) (v : Vec B m) :
    Fin.insertNth (α:=fun _ ↦ B) a.succ 1 (Fin.cons z v) = Fin.cons z (a.insertNth 1 v) := by
  funext l
  cases l using Fin.cases with
  | zero =>
    have h := Fin.insertNth_apply_succAbove (α:=fun _ ↦ B) a.succ (1:B) (Fin.cons z v) 0
    simpa only [Fin.succ_succAbove_zero,Fin.cons_zero] using h
  | succ l =>
    rw [Fin.cons_succ]
    obtain rfl | ⟨b,rfl⟩ := Fin.eq_self_or_eq_succAbove a l
    · simp
    · rw [← Fin.succ_succAbove_succ,Fin.insertNth_apply_succAbove,Fin.cons_succ,Fin.insertNth_apply_succAbove]

/-- The transition to the original affine Artin–Schreier chart when its
spatial homogenizing coordinate is a unit in the test ring. -/
theorem finiteRootPivotChange {m : ℕ} (a : Fin (m+1)) (z : Bˣ) (v : Vec B m) (y : B) :
    Spec.map (CommRingCat.ofHom (finiteRootTestMap φ (Fin.cons (z:B) v) y)) ≫ biprojectiveChart R (m+1) a.succ 0 =
      Spec.map (CommRingCat.ofHom (finiteRootTestMap φ ((z⁻¹:Bˣ) • a.insertNth 1 v) y)) ≫ biprojectiveChart R (m+1) 0 0 := by
  apply finiteRootTestMap_transition φ _ _ _ _ _ z
  intro l
  rw [pivotInsert,pivotInsert,insertSuccPivot,Fin.insertNth_zero]
  cases l using Fin.cases <;> simp [Pi.smul_apply,Units.smul_def]

end DimensionGrowth.WeilDeformation
