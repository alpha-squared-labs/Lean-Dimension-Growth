/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryEquivariance
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorTranslation

/-! Deck pullback on compact first cohomology in the actual generator
compactification, in the root and constant-field coordinates. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open scoped Classical

namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K k : Type) [Field K] [IsAlgClosed K] [Field k] [Fintype k] [Algebra k K]
variable (D : K[X]) (nz : D ≠ 0)
local notation "ι" => algebraMap k K
local notation "j" => generatorCompactOpen K k D
local notation "idx" => generatorCompactOpen_boundaryEquiv K k D nz
local notation "roots" => {b : K // b ∈ D.roots}
local notation "H" => compactCohomology j (constantModTwoModule _) 1

private def generatorRootOrbitTranslation (a : k) : Equiv.Perm (roots × k) :=
  (Equiv.refl _).prodCongr (Equiv.addRight a)

private theorem generatorDeckBoundaryAction (a : k) (y : Option (roots × k)) :
    (generatorProjectiveTranslation (ι a)).hom ((idx y).val) =
      (idx ((generatorRootOrbitTranslation K k D a).optionCongr y)).val := by
  cases y with
  | none => exact generatorProjectiveTranslation_boundaryDeck k D nz a none
  | some p => exact generatorProjectiveTranslation_boundaryDeck k D nz a (some p)

include nz in
/-- The extended deck map preserves the image of the original open cover. -/
theorem generatorDeckPreservesOpen (a : k) (x : _) :
    x ∈ Set.range j ↔ (generatorProjectiveTranslation (ι a)).hom x ∈ Set.range j :=
  openPreservedByBoundary j idx (generatorProjectiveTranslation (ι a))
    (generatorRootOrbitTranslation K k D a).optionCongr (generatorDeckBoundaryAction K k D nz a) x

/-- On actual compact cohomology, pullback along the deck map `z ↦ z+a`. -/
def generatorDeckFirstPullback (a : k) : AddMonoid.End H :=
  binaryCompactFirstPullback j (generatorProjectiveTranslation (ι a)) (generatorDeckPreservesOpen K k D nz a)

omit [IsAlgClosed K] [Fintype k] in
/-- The inverse of the deck automorphism on the complete line is the
translation by the embedded negative constant. -/
theorem generatorInverseTranslation (a : k) :
    (generatorProjectiveTranslation (ι a)).symm = generatorProjectiveTranslation (ι (-a)) := by
  apply Iso.ext
  rw [map_neg]
  exact generatorProjectiveTranslation_inv _

include nz in
/-- Pullback along the inverse of the generator's deck map. -/
def generatorInverseDeckFirstPullback (a : k) : AddMonoid.End H :=
  binaryCompactFirstPullback j (generatorProjectiveTranslation (ι a)).symm
    (by rw [generatorInverseTranslation K k a]; exact generatorDeckPreservesOpen K k D nz (-a))

theorem generatorInverseDeckFirstPullback_eq (a : k) :
    generatorInverseDeckFirstPullback K k D nz a = generatorDeckFirstPullback K k D nz (-a) := by
  unfold generatorInverseDeckFirstPullback generatorDeckFirstPullback
  simp only [generatorInverseTranslation]

variable [NeZero (2:K)]

/-- Direct deck pullback evaluates the original function at label `i+a`. -/
theorem generatorDeckFirstPullback_coordinates (a : k) (x : H) (b : roots) (i : k) :
    generatorCompactFirst_coordinates K k D nz (generatorDeckFirstPullback K k D nz a x) (b,i) =
      generatorCompactFirst_coordinates K k D nz x (b,i+a) :=
  projectiveLine_binaryCompactFirstPullback_coordinates K j idx (generatorProjectiveTranslation (ι a))
    (generatorRootOrbitTranslation K k D a) (generatorDeckBoundaryAction K k D nz a) x (b,i)

/-- Inverse deck pullback sends the value at `i` to the original value
at `i-a`, hence moves the delta function supported at `i` to `i+a`. -/
theorem generatorInverseDeckFirstPullback_coordinates (a : k) (x : H) (b : roots) (i : k) :
    generatorCompactFirst_coordinates K k D nz (generatorInverseDeckFirstPullback K k D nz a x) (b,i) =
      generatorCompactFirst_coordinates K k D nz x (b,i-a) := by
  rw [generatorInverseDeckFirstPullback_eq,generatorDeckFirstPullback_coordinates,sub_eq_add_neg]

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
