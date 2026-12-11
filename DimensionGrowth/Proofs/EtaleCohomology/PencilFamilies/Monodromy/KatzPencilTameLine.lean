/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameFibreDegree
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzLocal
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.FlatLength
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise

/-! Local terms in Riemann–Hurwitz for a cover with at most one tame
branch point, computed on the scheme fibre of the covering map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Discriminant
open Stacks.DiscreteValuationRing.Ramification
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

variable {k : Type} [Field k] {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
  [IsCurve k pX] [IsCurve k pY] [Smooth pX] [Smooth pY] (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsDominant f]

/-- This index uses the local rings of the original morphism. -/
abbrev curveLocalIndex (x : X) : ℕ :=
  letI := (f.stalkMap x).hom.toAlgebra
  ramificationIdx (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

include hf in
/-- The fibre stalk at a closed source point has length its ramification index. -/
theorem curveFibreLength_eq_index (x : X) (hx : IsClosed ({x} : Set X)) :
    (Module.length ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ((f.fiber (f x)).presheaf.stalk (f.asFiber x))).toNat =
      curveLocalIndex f x := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  obtain ⟨hdB,hdA,faith,_⟩ := localRings_of_isClosed pX pY f hf hx
  rw [← localFiberLength_eq_fiberStalkLength]
  have eq : Module.length B (specialFibre A B) = (curveLocalIndex f x : ℕ∞) := by
    rw [Module.length_eq_of_surjective (R := specialFibre A B) (S := B) Ideal.Quotient.mk_surjective]
    exact length_specialFibre (A := A) (B := B)
  exact congrArg ENat.toNat eq

variable [LocallyOfFiniteType f]
/-- Multiplicity of the Kähler different at a point. -/
abbrev curveDifferentMultiplicity (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸ IdealSheafData.stalk (kaehlerDifferent f) x)).toNat

include hf in
/-- A tame point contributes the length of its scheme fibre stalk minus one. -/
theorem tameDifferent_eq_fibreLength_sub_one (x : X) (hx : IsClosed ({x} : Set X))
    (tame : (letI := (f.residueFieldMap x).hom.toAlgebra; Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x)) ∧
      ¬ ringChar (Y.residueField (f x)) ∣ curveLocalIndex f x) {y : Y} (z : f.fiber y) (hz : f.fiberι y z = x) :
    curveDifferentMultiplicity f x =
      (Module.length ((f.fiber y).presheaf.stalk z) ((f.fiber y).presheaf.stalk z)).toNat - 1 := by
  have hxy : f x = y := hz ▸ ((f.fiberHomeo y) z).property
  subst y
  have eq : z = f.asFiber x := (f.fiberι _).isEmbedding.injective (hz.trans (f.fiberι_asFiber x).symm)
  subst z
  rw [curveFibreLength_eq_index pX pY f hf x hx]
  exact congrArg ENat.toNat ((multiplicity_kaehlerDifferent_eq_iff pX pY f hf hx).mpr tame)

omit [IsDominant f] in
theorem curveDifferentMultiplicity_of_etaleAt (x : X) (h : EtaleAt f x) : curveDifferentMultiplicity f x = 0 := by
  have outside := notMem_support_kaehlerDifferent_of_etaleAt f h
  have zero : Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸ IdealSheafData.stalk (kaehlerDifferent f) x) = 0 := by
    rw [(Stacks.Divisors.stalk_eq_top_iff_notMem_support (kaehlerDifferent f) x).mpr outside]
    exact Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr rfl)
  exact congrArg ENat.toNat zero

include hf in
/-- If all ramification is tame and confined to one geometric point,
the total different multiplicity is strictly smaller than the degree. -/
theorem singleBranchDifferent_lt_degree [IsFinite f] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d]
    (y : Y) (hy : IsClosed ({y} : Set Y)) [IsAlgClosed (Y.residueField y)] [Nonempty (f.fiber y)]
    (away : ∀ x, f x ≠ y → EtaleAt f x)
    (tame : ∀ x, f x = y →
      (letI := (f.residueFieldMap x).hom.toAlgebra; Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x)) ∧
        ¬ ringChar (Y.residueField (f x)) ∣ curveLocalIndex f x) :
    ∑ᶠ x : X, curveDifferentMultiplicity f x < d := by
  classical
  let i := f.fiberι y
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip inferInstance
  have supp : Function.support (curveDifferentMultiplicity f) ⊆ Set.range i := by
    intro x hx
    by_contra miss
    have hxy : f x ≠ y := fun eq ↦ miss ⟨(f.fiberHomeo y).symm ⟨x,eq⟩,
      congrArg Subtype.val ((f.fiberHomeo y).apply_symm_apply ⟨x,eq⟩)⟩
    exact hx (curveDifferentMultiplicity_of_etaleAt f x (away x hxy))
  have reduce : ∑ᶠ x : X, curveDifferentMultiplicity f x = ∑ᶠ z : f.fiber y, curveDifferentMultiplicity f (i z) := by
    rw [← finsum_mem_range i.isClosedEmbedding.injective, ← finsum_mem_inter_support,
      Set.inter_eq_right.mpr supp, finsum_mem_support]
  rw [reduce]
  apply lt_of_eq_of_lt _ (geometricFiniteFibre_tameSum_lt f d y)
  apply finsum_congr
  intro z
  have hz : IsClosed ({i z} : Set X) := by
    simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := z))
  exact tameDifferent_eq_fibreLength_sub_one pX pY f hf (i z) hz (tame (i z) ((f.fiberHomeo y) z).property) z rfl
end DimensionGrowth.Katz
