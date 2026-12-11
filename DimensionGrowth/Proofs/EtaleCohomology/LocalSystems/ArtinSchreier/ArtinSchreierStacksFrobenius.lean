/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSchemeMonodromy
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FrobeniusSplitting.LocalFrobeniusAction

/-! Frobenius comparison using the closed-point element of the Stacks
fundamental group with any closure and path in its Frobenius data. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [ConnectedSpace (Spec (.of A))] [Field K] (r : A) (ψ : AddChar k K)
local notation "X" => Spec (CommRingCat.of A)
variable (x : GeometricPoint (Spec (.of A))) (y : closedPoints (Spec (.of A)))

/-- Evaluation in the residue field of a point of an affine scheme. -/
abbrev residueEval (y : closedPoints (Spec (.of A))) : A →+* (Spec (.of A)).residueField y.val := (Spec.preimage ((X).fromSpecResidueField y.val)).hom

/-- The geometric Frobenius element of every Stacks closed-point datum acts on
the project phase by its residue-field trace. -/
theorem character_closedPointFrobenius (c : FrobeniusData x y) :
    letI := c.finite_residueField
    letI := ((residueEval y).comp (algebraMap k A)).toAlgebra
    (character r ψ x (fibreLift (k := k) r x) c.element⁻¹ : K) =
      ψ (Algebra.trace k ((Spec (.of A)).residueField y.val) (residueEval y r)) := by
  let L := (X).residueField y.val
  let φ := residueEval y
  let : Finite L := c.finite_residueField
  let : Fintype L := Fintype.ofFinite _
  let : Algebra k L := (φ.comp (algebraMap k A)).toAlgebra
  let : Algebra k c.closure := ((algebraMap L c.closure).comp (algebraMap k L)).toAlgebra
  let : IsScalarTower k L c.closure := IsScalarTower.of_algebraMap_eq' rfl
  let T := Stacks.ArtinSchreier.torsorCover k A r
  let v := fibreLift (k := k) r c.geometricPoint
  let t := T.character c.geometricPoint v
  let h : Cover k r →+* c.closure := (Stacks.ArtinSchreier.fiberRingHom v).hom
  let u : c.closure := Stacks.ArtinSchreier.fiberRoot v
  have onBase (a : A) : h (algebraMap A (Cover k r) a) = algebraMap L c.closure (φ a) := by
    have m : CommRingCat.ofHom (algebraMap A (Cover k r)) ≫ Stacks.ArtinSchreier.fiberRingHom v =
        Spec.preimage ((X).fromSpecResidueField y.val) ≫ CommRingCat.ofHom (algebraMap L c.closure) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Stacks.ArtinSchreier.spec_map_fiberRingHom, Spec.map_preimage]
      exact v.property
    exact congrArg (fun f ↦ CommRingCat.Hom.hom f a) m
  have root : u ^ Fintype.card k - u = algebraMap L c.closure (φ r) := by
    have e := Stacks.ArtinSchreier.fiberRoot_pow_card v
    change u ^ Fintype.card k = u + h (algebraMap A (Cover k r) r) at e
    rw [onBase] at e
    linear_combination e
  have acted : Stacks.ArtinSchreier.fiberRingHom (c.localElement • v) =
      Stacks.ArtinSchreier.fiberRingHom v ≫ CommRingCat.ofHom c.frobenius.toRingEquiv.toRingHom := by
    apply Spec.map_injective
    rw [Stacks.ArtinSchreier.spec_map_fiberRingHom, Spec.map_comp, Stacks.ArtinSchreier.spec_map_fiberRingHom]
    exact c.localElement_app_apply _ v
  have e := congrArg Stacks.ArtinSchreier.fiberRingHom (T.smul_eq_character c.geometricPoint v c.localElement v)
  change Stacks.ArtinSchreier.fiberRingHom (c.localElement • v) =
    Stacks.ArtinSchreier.fiberRingHom ((finiteEtaleFiberFunctor c.geometricPoint).map
      (Stacks.ArtinSchreier.coverTranslate k A r (t c.localElement).toAdd) v) at e
  rw [acted, Stacks.ArtinSchreier.fiberRingHom_map_coverTranslate] at e
  have moved := congrArg (fun f ↦ CommRingCat.Hom.hom f (generator k r)) e
  change c.frobenius u = h (Stacks.ArtinSchreier.translate k r (t c.localElement).toAdd
    (AdjoinRoot.root (Stacks.ArtinSchreier.poly k r))) at moved
  rw [Stacks.ArtinSchreier.translate_root, map_add] at moved
  have constants (a : k) : h (algebraMap k (Cover k r) a) = algebraMap k c.closure a := by
    rw [IsScalarTower.algebraMap_apply k A (Cover k r), onBase]
    rfl
  change c.frobenius u = u + h (algebraMap k (Cover k r) (t c.localElement).toAdd) at moved
  rw [constants] at moved
  have eq : t c.localElement = translation root c.frobenius := by
    apply Multiplicative.toAdd.injective
    apply (algebraMap k c.closure).injective
    rw [translation_spec]
    linear_combination -moved
  have transport : c.element⁻¹ = etaleFundamentalGroupMulEquiv c.path c.localElement⁻¹ :=
    ((etaleFundamentalGroupMulEquiv c.path).map_inv c.localElement).symm
  rw [transport, character_transport r ψ c.path v _ _]
  change (ψ.toMonoidHom.toHomUnits ((t c.localElement⁻¹)⁻¹) : K) = _
  rw [t.map_inv, inv_inv, eq]
  have val := geometricFrobenius_value ψ root
  change (↑((ψ.toMonoidHom.toHomUnits (translation root (c.frobenius⁻¹)))⁻¹) : K) = _ at val
  rw [(translation root).map_inv, ψ.toMonoidHom.toHomUnits.map_inv, inv_inv] at val
  exact val

/-- The local matrix trace on the left side of the rational trace formula. -/
theorem phaseRepresentation_closedPointTrace (c : FrobeniusData x y) :
    letI := c.finite_residueField
    letI := ((residueEval y).comp (algebraMap k A)).toAlgebra
    (phaseRepresentation r ψ x c.element⁻¹).val.trace =
      ψ (Algebra.trace k ((Spec (.of A)).residueField y.val) (residueEval y r)) := by
  change (Matrix.scalar (Fin 1) (character r ψ x _ c.element⁻¹ : K)).trace = _
  simpa only [Matrix.trace_fin_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    using character_closedPointFrobenius r ψ x y c

end DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
