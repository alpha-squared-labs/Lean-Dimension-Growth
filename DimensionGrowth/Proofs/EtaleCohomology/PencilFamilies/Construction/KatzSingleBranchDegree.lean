/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzPencilTameLine
import Mathlib.AlgebraicGeometry.Artinian
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldEvaluation

/-! The degree of the different in the closed-point form of Riemann–Hurwitz
for a smooth curve cover over an algebraically closed field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

/-- The residue algebra used in the degree of a divisor at a geometric
closed point is canonically isomorphic to the base field. -/
theorem closedPointResidue_bijective (pX : X ⟶ Spec (.of k)) [LocallyOfFiniteType pX]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    letI : Algebra k (X.presheaf.stalk x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
    Function.Bijective (algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have fin : IsFinite (X.fromSpecResidueField x ≫ pX) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [fromSpecResidueField_comp, IsFinite.SpecMap_iff] at fin
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have : Module.Finite k (X.residueField x) := fin
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := X.residueField x)

variable (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
  [IsCurve k pX] [IsCurve k pY] [Smooth pX] [Smooth pY]
  (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsDominant f] [LocallyOfFiniteType f] [IsFinite f]

include hf in
/-- With at most one tame branch point, the closed-point sum of different
multiplicities weighted by residue degree is strictly less than the cover degree. -/
theorem singleBranchDifferentDegree_lt (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d]
    (y : Y) (hy : IsClosed ({y} : Set Y)) [Nonempty (f.fiber y)]
    (away : ∀ x, f x ≠ y → EtaleAt f x)
    (tame : ∀ x, f x = y →
      (letI := (f.residueFieldMap x).hom.toAlgebra; Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x)) ∧
        ¬ ringChar (Y.residueField (f x)) ∣ curveLocalIndex f x) :
    (∑ᶠ x : {x : X // IsClosed ({x} : Set X)},
      letI : Algebra k (X.presheaf.stalk x.val) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
      curveDifferentMultiplicity f x.val * Module.finrank k (IsLocalRing.ResidueField (X.presheaf.stalk x.val))) < d := by
  classical
  let : Algebra k (Y.presheaf.stalk y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ Y.presheaf.germ ⊤ y (by simp)).hom.toAlgebra
  have : IsAlgClosed (Y.residueField y) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective _ (closedPointResidue_bijective pY y hy))
  have total := singleBranchDifferent_lt_degree pX pY f hf d y hy away tame
  let i := f.fiberι y
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip inferInstance
  let C := {x : X // IsClosed ({x} : Set X)}
  have support : Function.support (curveDifferentMultiplicity f) ⊆ Set.range (Subtype.val : C → X) := by
    intro x hx
    have eq : f x = y := by
      by_contra h
      exact hx (curveDifferentMultiplicity_of_etaleAt f x (away x h))
    let z := (f.fiberHomeo y).symm ⟨x,eq⟩
    have hz : i z = x := congrArg Subtype.val ((f.fiberHomeo y).apply_symm_apply ⟨x,eq⟩)
    have closed : IsClosed ({i z} : Set X) := by
      simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := z))
    exact ⟨⟨x,hz ▸ closed⟩,rfl⟩
  convert total using 1
  calc
    _ = ∑ᶠ x : C, curveDifferentMultiplicity f x.val := by
      apply finsum_congr
      intro x
      let : Algebra k (X.presheaf.stalk x.val) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
      rw [Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (closedPointResidue_bijective pX x.val x.property), mul_one]
    _ = _ := by
      rw [← finsum_mem_range (g := (Subtype.val : C → X)) Subtype.val_injective, ← finsum_mem_inter_support,
        Set.inter_eq_right.mpr support, finsum_mem_support]

end DimensionGrowth.Katz
