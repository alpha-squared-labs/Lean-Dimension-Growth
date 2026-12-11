/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGeometricCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
/-! Positive higher direct images of arbitrary module sheaves vanish for finite schemes
over any field. This is the vanishing
part of Weil II, proof of Theorem 3.3.1(f), over a finite field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {R : Type} [CommRing R]
local notation "Ω" => SeparableClosure K
local notation "S" => Spec (CommRingCat.of K)
local notation "s" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))
local notation "Φ" => Scheme.pointSmallEtale (s)
local notation "M" => ModuleCat.{0} R

theorem field_geometricStalk_detects_zero (P : Sheaf (S).smallEtaleTopology (ModuleCat.{0} R))
    (zero : IsZero ((Φ).sheafFiber.obj P)) : IsZero P := by
  let a (_ : Unit) := s
  have cover : ⋃ j, Set.range (a j) = Set.univ := by
    ext x
    exact iff_of_true (Set.mem_iUnion.mpr ⟨(),default,Subsingleton.elim _ _⟩) (Set.mem_univ _)
  have fam := Scheme.isConservative_pointSmallEtale («Ω» := fun _ : Unit ↦ Ω) a cover
  apply ((fam.jointlyReflectIsomorphisms (ModuleCat.{0} R)).isZero_iff).mpr
  rintro ⟨_,⟨j⟩⟩
  exact zero

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) [fin : IsFinite f]
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
include fin in
theorem finiteField_higherDirectImage_zero (n : ℕ) :
    IsZero (((EtaleBaseChange.push f R).rightDerived (n+1)).obj F) := by
  exact EtaleBaseChange.finite_higherDirectImage_zero f R F n
end DimensionGrowth.Deligne
