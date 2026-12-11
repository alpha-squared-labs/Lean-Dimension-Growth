/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters
import all DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffinePointTrace

/-! Group the quadratic-character-weighted points of an affine scheme by
closed point and residue-field embedding for the compact trace formula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] (E : Type) [Field E] [Algebra k E]
variable {R : Type} [CommRing R] (ψ : AddChar k R) (P u : A)
local notation "scheme" => Spec (.of A)
local notation "base" => Spec.algebraMap k A

def signedResidueCharacter (y : (scheme)) : R :=
  affineResidueCharacter ψ P y * (if _h : Finite ((scheme).residueField y) then
    letI := Fintype.ofFinite ((scheme).residueField y)
    (quadraticChar ((scheme).residueField y) (affineResidueEval y u) : R) else 0)

variable [Algebra.FiniteType k A] [Fintype k] [Fintype E]
local instance : LocallyOfFiniteType (Spec.algebraMap k A) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
omit [Fintype k] [Algebra.FiniteType k A] in
private theorem signedExtensionPointValue (odd : ringChar k ≠ 2) (y : (scheme)) (σ : residueEmbeddings (base) E y) :
    let v := (fieldValuedPointsEquiv (base) E).symm ⟨y,σ⟩
    ψ (Algebra.trace k E ((Spec.preimage v.val).hom P)) * (quadraticChar E ((Spec.preimage v.val).hom u) : R) =
      (signedResidueCharacter ψ P u y) ^ (Module.finrank k E / residueDegree (base) y) := by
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
  have add := affine_extension_point_value E ψ P y σ
  simp only [signedResidueCharacter, dite_eq_left (show Finite ((scheme).residueField y) from inferInstance),mul_pow]
  apply congrArg₂ (· * ·) add
  change (quadraticChar E ((Spec.preimage (Spec.map σ.val ≫ (scheme).fromSpecResidueField y)).hom u) : R) = _
  rw [eq,rel]
  let := Fintype.ofFinite L
  have := quadraticCharacter_norm (L:=L) (M:=E) ((Algebra.ringChar_eq k L) ▸ odd) ((Algebra.ringChar_eq k E) ▸ odd)
    (algebraMap L E (φ u))
  rw [Algebra.norm_algebraMap, map_pow] at this
  exact (congrArg (fun t : ℤ ↦ (t : R)) this.symm).trans (Int.cast_pow ..)

/-- Regrouping the extension sum by the actual closed points, with
the residue decorations and divisibility weights of the lisse trace formula. -/
theorem signedFieldPoint_trace (odd : ringChar k ≠ 2) :
    (∑ᶠ t : (A →ₐ[k] E), (ψ (Algebra.trace k E (t P)) * (quadraticChar E (t u) : R))) =
      ∑ᶠ y : closedPoints (scheme), ∑ᶠ _ : residueDegree (base) y.val ∣ Module.finrank k E,
        (residueDegree (base) y.val : R) * signedResidueCharacter ψ P u y.val ^
          (Module.finrank k E / residueDegree (base) y.val) := by
  classical
  let N := Module.finrank k E
  let V (y : (scheme)) := signedResidueCharacter ψ P u y ^ (N / residueDegree (base) y)
  let S := (closedPointsDegreeLE (base) N).filter (fun y ↦ residueDegree (base) y.val ∣ N)
  have support (y : closedPoints (scheme)) : residueDegree (base) y.val ∣ N ↔ y ∈ S := by
    simp only [S,Finset.mem_filter,closedPointsDegreeLE,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Nat.le_of_dvd Module.finrank_pos h,h⟩,And.right⟩
  rw [finsum_cond_eq_sum_of_cond_iff (t := S) _ fun {_} _ ↦ support _]
  have grouped := finsum_fieldValuedPoints_eq_sum (base) E V
  suffices (∑ᶠ t : (A →ₐ[k] E), (ψ (Algebra.trace k E (t P)) * (quadraticChar E (t u) : R))) =
      ∑ᶠ v : fieldValuedPoints (base) E, V ((fieldValuedPointsEquiv (base) E v).1) by
    rw [this,grouped]
    simp only [S,V,N,nsmul_eq_mul]
  rw [← finsum_comp_equiv (affineFieldPointEquiv (A := A) E)]
  apply finsum_congr
  intro t
  let v := affineFieldPointEquiv (A := A) E t
  let c := fieldValuedPointsEquiv (base) E v
  have h := signedExtensionPointValue E ψ P u odd c.1 c.2
  change (ψ (Algebra.trace k E ((Spec.preimage ((fieldValuedPointsEquiv (base) E).symm c).val).hom P)) *
    (quadraticChar E ((Spec.preimage ((fieldValuedPointsEquiv (base) E).symm c).val).hom u) : R)) = _ at h
  rw [show (fieldValuedPointsEquiv (base) E).symm c = v from Equiv.symm_apply_apply _ _] at h
  change (ψ (Algebra.trace k E (t P)) * (quadraticChar E (t u) : R)) = signedResidueCharacter ψ P u c.1 ^ (Module.finrank k E / residueDegree (base) c.1)
  simpa only [v,affineFieldPointEquiv,Equiv.coe_fn_mk,Spec.preimage_map,CommRingCat.hom_ofHom,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using h


end DimensionGrowth.BettiPhaseGraph
