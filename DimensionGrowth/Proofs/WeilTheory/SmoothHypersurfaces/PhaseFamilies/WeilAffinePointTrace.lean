/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointSum

/-! Regroup affine extension-field points by their residue field embeddings. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open Stacks.EtaleCohomology
namespace DimensionGrowth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] (E : Type) [Field E] [Algebra k E]
local notation "scheme" => Spec (.of A)
local notation "base" => Spec.algebraMap k A

/-- Points of an affine scheme over an extension are its coordinate algebra maps. -/
def affineFieldPointEquiv : (A →ₐ[k] E) ≃ fieldValuedPoints (base) E where
  toFun t := ⟨Spec.map (CommRingCat.ofHom t.toRingHom), by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext t.commutes))⟩
  invFun y := { (Spec.preimage y.val).hom with
    commutes' := fun a ↦ by
      have h : CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage y.val = CommRingCat.ofHom (algebraMap k E) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage]
        exact y.property
      exact congrArg (fun f ↦ CommRingCat.Hom.hom f a) h }
  left_inv t := by ext a; simp [Spec.preimage_map]
  right_inv y := Subtype.ext (Spec.map_preimage y.val)

section
variable [Algebra.FiniteType k A]
local instance : LocallyOfFiniteType (Spec.algebraMap k A) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
abbrev affineResidueEval (y : (scheme)) : A →+* (scheme).residueField y :=
  (Spec.preimage ((scheme).fromSpecResidueField y)).hom

omit [Algebra.FiniteType k A] in
private theorem affine_residue_constants (y : (scheme)) :
    fieldToResidue (base) y = CommRingCat.ofHom ((affineResidueEval y).comp (algebraMap k A)) := by
  let L : Type := (scheme).residueField y
  let : Algebra k L := ((affineResidueEval y).comp (algebraMap k A)).toAlgebra
  have eq := (fromSpecResidueField_comp_eq_iff (base) L y (𝟙 _)).mp (by
    rw [Spec.map_id]
    change (𝟙 (Spec ((scheme).residueField y)) ≫ (scheme).fromSpecResidueField y) ≫ (base) = _
    rw [Category.id_comp]
    calc
      (scheme).fromSpecResidueField y ≫ (base) =
          Spec.map (Spec.preimage ((scheme).fromSpecResidueField y)) ≫ (base) := by rw [Spec.map_preimage]
      _ = _ := (Spec.map_comp _ _).symm)
  exact CommRingCat.hom_ext (congrArg CommRingCat.Hom.hom eq)


variable {R : Type} [CommRing R] (ψ : AddChar k R) (P : A)

/-- Local value before taking the power indexed by the residue degree. -/
def affineResidueCharacter (y : (scheme)) : R :=
  letI := ((affineResidueEval y).comp (algebraMap k A)).toAlgebra
  ψ (Algebra.trace k ((scheme).residueField y) (affineResidueEval y P))

variable [Fintype k] [Fintype E]

omit [Fintype k] [Algebra.FiniteType k A] in
private theorem affine_extension_point_value (y : (scheme)) (σ : residueEmbeddings (base) E y) :
    let v := (fieldValuedPointsEquiv (base) E).symm ⟨y,σ⟩
    ψ (Algebra.trace k E ((Spec.preimage v.val).hom P)) =
      (affineResidueCharacter ψ P y) ^ (Module.finrank k E / residueDegree (base) y) := by
  let L : Type := (scheme).residueField y
  let φ := affineResidueEval y
  let : Algebra k L := (φ.comp (algebraMap k A)).toAlgebra
  let : Algebra L E := σ.val.hom.toAlgebra
  let : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq' (by
    have h := congrArg (fun a ↦ a ≫ σ.val) (affine_residue_constants (k := k) y)
    exact congrArg CommRingCat.Hom.hom (σ.property.symm.trans h))
  let : Finite L := Finite.of_injective _ σ.val.hom.injective
  have deg : residueDegree (base) y = Module.finrank k L := by
    unfold residueDegree
    rw [affine_residue_constants]
  have rel : Module.finrank k E / residueDegree (base) y = Module.finrank L E := by
    rw [deg, ← Module.finrank_mul_finrank k L E, Nat.mul_div_cancel_left _ Module.finrank_pos]
  have eq : Spec.preimage (Spec.map σ.val ≫ (scheme).fromSpecResidueField y) =
      Spec.preimage ((scheme).fromSpecResidueField y) ≫ σ.val := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  change ψ (Algebra.trace k E ((Spec.preimage (Spec.map σ.val ≫ (scheme).fromSpecResidueField y)).hom P)) = _
  rw [eq,rel]
  change ψ (Algebra.trace k E (algebraMap L E (φ P))) = ψ (Algebra.trace k L (φ P)) ^ _
  rw [← Algebra.trace_trace (S := L), Algebra.trace_algebraMap, map_nsmul, ψ.map_nsmul_eq_pow]

/-- Regrouping the extension sum by the actual closed points, with
the residue decorations and divisibility weights of the lisse trace formula. -/
theorem affineFieldPoint_trace :
    (∑ᶠ t : (A →ₐ[k] E), ψ (Algebra.trace k E (t P))) =
      ∑ᶠ y : closedPoints (scheme), ∑ᶠ _ : residueDegree (base) y.val ∣ Module.finrank k E,
        (residueDegree (base) y.val : R) * affineResidueCharacter ψ P y.val ^
          (Module.finrank k E / residueDegree (base) y.val) := by
  classical
  let N := Module.finrank k E
  let V (y : (scheme)) := affineResidueCharacter ψ P y ^ (N / residueDegree (base) y)
  let S := (closedPointsDegreeLE (base) N).filter (fun y ↦ residueDegree (base) y.val ∣ N)
  have support (y : closedPoints (scheme)) : residueDegree (base) y.val ∣ N ↔ y ∈ S := by
    simp only [S,Finset.mem_filter,closedPointsDegreeLE,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Nat.le_of_dvd Module.finrank_pos h,h⟩,And.right⟩
  rw [finsum_cond_eq_sum_of_cond_iff (t := S) _ fun {_} _ ↦ support _]
  have grouped := finsum_fieldValuedPoints_eq_sum (base) E V
  suffices (∑ᶠ t : (A →ₐ[k] E), ψ (Algebra.trace k E (t P))) =
      ∑ᶠ v : fieldValuedPoints (base) E, V ((fieldValuedPointsEquiv (base) E v).1) by
    rw [this,grouped]
    simp only [S,V,N,nsmul_eq_mul]
  rw [← finsum_comp_equiv (affineFieldPointEquiv (A := A) E)]
  apply finsum_congr
  intro t
  let v := affineFieldPointEquiv (A := A) E t
  let c := fieldValuedPointsEquiv (base) E v
  have h := affine_extension_point_value E ψ P c.1 c.2
  change ψ (Algebra.trace k E ((Spec.preimage ((fieldValuedPointsEquiv (base) E).symm c).val).hom P)) = _ at h
  rw [show (fieldValuedPointsEquiv (base) E).symm c = v from Equiv.symm_apply_apply _ _] at h
  change ψ (Algebra.trace k E (t P)) = affineResidueCharacter ψ P c.1 ^ (Module.finrank k E / residueDegree (base) c.1)
  simpa only [v,affineFieldPointEquiv,Equiv.coe_fn_mk,Spec.preimage_map,CommRingCat.hom_ofHom,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using h

end
end DimensionGrowth
