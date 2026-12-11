/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbySpecializationUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.Basic

/-! A field extension between separably closed points detects vanishing of the
same stalk, allowing the algebraically closed geometric points of Stacks. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R K L : Type} [CommRing R] [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
variable (s : Spec (.of K) ⟶ X) (a : Spec (.of L) ⟶ Spec (.of K))
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

omit [IsSepClosed K] in
/-- A single geometric point above the unique point of Spec K detects whether
the whole inverse image of the coefficient sheaf is zero. -/
private theorem pullback_zero_of_fieldStalk
    (h : IsZero ((Scheme.pointSmallEtale (a ≫ s)).sheafFiber.obj F)) :
    IsZero ((arithmeticPullback s (ModuleCat.{0} R)).obj F) := by
  have pts := Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ a) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨(), default, Subsingleton.elim _ _⟩)
  apply ((pts.jointlyReflectIsomorphisms (ModuleCat.{0} R)).isZero_iff).mpr
  rintro ⟨_,⟨_⟩⟩
  exact h.of_iso ((arithmeticPullbackStalk s (ModuleCat.{0} R) a).app F)

/-- In particular vanishing at an algebraic closure and at the separable
closure used in the support bound are equivalent. -/
theorem geometricStalk_zero_iff_extension :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F) ↔
      IsZero ((Scheme.pointSmallEtale (a ≫ s)).sheafFiber.obj F) := by
  let idK := 𝟙 (Spec (.of K))
  constructor
  · intro h
    have z := pullback_zero_of_fieldStalk s idK F (by simpa only [idK, Category.id_comp] using h)
    exact (((Scheme.pointSmallEtale a).sheafFiber (A := ModuleCat.{0} R)).map_isZero z).of_iso
      ((arithmeticPullbackStalk s (ModuleCat.{0} R) a).app F).symm
  · intro h
    have z := pullback_zero_of_fieldStalk s a F h
    have t := (((Scheme.pointSmallEtale idK).sheafFiber (A := ModuleCat.{0} R)).map_isZero z).of_iso
      ((arithmeticPullbackStalk s (ModuleCat.{0} R) idK).app F).symm
    simpa only [idK, Category.id_comp] using t

/-- The Stacks geometric point over an existing separably closed field point. -/
@[expose] def algebraicallyClosedPoint : GeometricPoint X where
  residueField := AlgebraicClosure K
  hom := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ s

end DimensionGrowth.EtaleNearbyCycles
