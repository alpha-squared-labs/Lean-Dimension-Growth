/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import Mathlib.FieldTheory.Normal.Basic

/-! Heights on geometric planes normalized to a fixed ground number field.
Two finite models are compared in their compositum. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem planeFieldExtension_tower {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] {n : ℕ} (U : Submodule K (Vec K n)) :
    planeFieldExtension M (planeFieldExtension L U) = planeFieldExtension M U := by
  let b := finBasis K U
  let z (i : Fin (finrank K U)) := (b i : Vec K n)
  have sp : Submodule.span K (Set.range z) = U := subspaceBasis_span b
  conv_lhs => rw [← sp,planeFieldExtension_frame,planeFieldExtension_frame]
  conv_rhs => rw [← sp,planeFieldExtension_frame]
  apply congrArg (fun f : Fin (finrank K U) → Vec M n ↦ Submodule.span M (Set.range f))
  funext i j
  exact (IsScalarTower.algebraMap_apply K L M _).symm

/-- An isomorphism of number fields preserves relative heights of the
transported planes. -/
theorem planeHeight_of_ringEquiv {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}
    (σ : K ≃+* L) (U : Submodule K (Vec K n)) (V : Submodule L (Vec L n))
    (eq : extendVec (n := n) σ.toRingHom '' (U : Set (Vec K n)) = (V : Set (Vec L n))) : planeHeight V = planeHeight U := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  let e : K ≃ₐ[K] L := AlgEquiv.ofCommutes σ (fun _ ↦ rfl)
  have fd : finrank K L = 1 := e.toLinearEquiv.finrank_eq.symm.trans (finrank_self K)
  have extension : planeFieldExtension L U = V := by
    change Submodule.span L (extendVec σ.toRingHom '' (U : Set _)) = V
    rw [eq,Submodule.span_eq]
  simpa only [extension,fd,pow_one] using planeHeight_fieldExtension (L := L) U

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Relative height in a finite field of definition, with its degree
over K divided out in logarithmic units. -/
def planeHeightInField (E : IntermediateField K (Alg K)) [FiniteDimensional K E]
    (U : Submodule (Alg K) (Vec (Alg K) n)) : ℝ :=
  let _ : NumberField E := NumberField.of_module_finite K E
  planeHeight (planeFieldPoints E U) ^ ((finrank K E:ℝ)⁻¹)

private theorem planeHeightInField_of_le {E L : IntermediateField K (Alg K)}
    [FiniteDimensional K E] [FiniteDimensional K L] (sub : E ≤ L) (U : Submodule (Alg K) (Vec (Alg K) n))
    (model : planeFieldExtension (Alg K) (planeFieldPoints E U) = U) :
    planeHeightInField L U = planeHeightInField E U := by
  let _ : NumberField E := NumberField.of_module_finite K E
  let _ : NumberField L := NumberField.of_module_finite K L
  let _ : Algebra E L := (IntermediateField.inclusion sub).toAlgebra
  let _ : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower E L (Alg K) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : FiniteDimensional E L := FiniteDimensional.right K E L
  have changeField : planeFieldPoints L U = planeFieldExtension L (planeFieldPoints E U) := by
    calc _ = planeFieldPoints L (planeFieldExtension (Alg K) (planeFieldExtension L (planeFieldPoints E U))) :=
           congrArg (planeFieldPoints L) ((planeFieldExtension_tower (L := L) (planeFieldPoints E U)).trans model).symm
         _ = _ := planeFieldPoints_extension _
  change planeHeight (planeFieldPoints L U)^((finrank K L:ℝ)⁻¹) =
    planeHeight (planeFieldPoints E U)^((finrank K E:ℝ)⁻¹)
  have hp : 0 ≤ planeHeight (planeFieldPoints E U) := (Height.mulHeight_pos _).le
  rw [changeField,planeHeight_fieldExtension,← Real.rpow_natCast,← Real.rpow_mul hp,
    ← finrank_mul_finrank K E L,Nat.cast_mul]
  congr 1
  have hn : (finrank E L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  field_simp

/-- If two finite fields both define the given plane, they give the
same K-normalized height. Neither needs to contain the other. -/
theorem planeHeightInField_eq {E L : IntermediateField K (Alg K)} [FiniteDimensional K E] [FiniteDimensional K L]
    (U : Submodule (Alg K) (Vec (Alg K) n))
    (e : planeFieldExtension (Alg K) (planeFieldPoints E U) = U)
    (l : planeFieldExtension (Alg K) (planeFieldPoints L U) = U) :
    planeHeightInField E U = planeHeightInField L U :=
  (planeHeightInField_of_le (L := E ⊔ L) le_sup_left U e).symm.trans
    (planeHeightInField_of_le (L := E ⊔ L) le_sup_right U l)

theorem normalizedPlaneHeight_exists (U : Submodule (Alg K) (Vec (Alg K) n)) :
    ∃ J : ℝ, ∀ (E : IntermediateField K (Alg K)) [FiniteDimensional K E],
      planeFieldExtension (Alg K) (planeFieldPoints E U) = U → J = planeHeightInField E U := by
  obtain ⟨L,fd,_,_,h⟩ := commonField_geometricPlanes K (fun _ : Unit ↦ U) (fun _ : Empty ↦ 0)
  let _ : FiniteDimensional K L := fd
  exact ⟨planeHeightInField L U,fun E _ e ↦ planeHeightInField_eq U (h ()) e⟩

/-- Projective Plücker height on a geometric plane, measured relative
to K. Use geometricPlaneHeight_eq to compute it in any field of definition. -/
def geometricPlaneHeight (K : Type) [Field K] [NumberField K] (U : Submodule (Alg K) (Vec (Alg K) n)) : ℝ :=
  (normalizedPlaneHeight_exists U).choose

theorem geometricPlaneHeight_eq (U : Submodule (Alg K) (Vec (Alg K) n))
    (E : IntermediateField K (Alg K)) [FiniteDimensional K E]
    (model : planeFieldExtension (Alg K) (planeFieldPoints E U) = U) :
    geometricPlaneHeight K U = planeHeightInField E U := (normalizedPlaneHeight_exists U).choose_spec E model

theorem geometricPlaneHeight_baseSpace (U : Submodule K (Vec K n)) :
    geometricPlaneHeight K (baseSpace U) = planeHeight U := by
  obtain ⟨E,fd,_,_,h⟩ := commonField_geometricPlanes K (fun _ : Unit ↦ baseSpace U) (fun _ : Empty ↦ 0)
  let _ : FiniteDimensional K E := fd
  let _ : NumberField E := NumberField.of_module_finite K E
  have up : planeFieldPoints E (baseSpace U) = planeFieldExtension E U := by
    change planeFieldPoints E (planeFieldExtension (Alg K) U) = _
    rw [← planeFieldExtension_tower (L := E),planeFieldPoints_extension]
  rw [geometricPlaneHeight_eq _ E (h ())]
  change planeHeight (planeFieldPoints E (baseSpace U)) ^ ((finrank K E:ℝ)⁻¹) = _
  rw [up,planeHeight_fieldExtension]
  exact Real.pow_rpow_inv_natCast (Height.mulHeight_pos _).le finrank_pos.ne'

/-- Conjugate planes have equal K-normalized heights, including when
the individual planes do not descend to the original number field. -/
theorem geometricPlaneHeight_conjugate (σ : Alg K ≃ₐ[K] Alg K)
    (U V : Submodule (Alg K) (Vec (Alg K) n))
    (image : extendVec (n := n) σ.toRingHom '' (U : Set (Vec (Alg K) n)) = (V : Set (Vec (Alg K) n))) :
    geometricPlaneHeight K U = geometricPlaneHeight K V := by
  obtain ⟨E,fd,normal,_,h⟩ := commonField_geometricPlanes K (fun i : Fin 2 ↦ ![U,V] i) (fun _ : Empty ↦ 0)
  let _ : FiniteDimensional K E := fd
  let _ : Normal K E := normal
  let _ : NumberField E := NumberField.of_module_finite K E
  let e := σ.restrictNormal E
  have cm (x : Vec E n) : extendVec (algebraMap E (Alg K)) (extendVec e.toRingHom x) =
      extendVec σ.toRingHom (extendVec (algebraMap E (Alg K)) x) := funext fun j ↦ σ.restrictNormal_commutes E (x j)
  have mg (x : Vec (Alg K) n) : extendVec σ.toRingHom x ∈ V ↔ x ∈ U := by
    change extendVec σ.toRingHom x ∈ (V : Set _) ↔ _
    rw [← image]
    constructor
    · rintro ⟨z,hz,eq⟩; exact (show z = x from funext fun j ↦ σ.injective (congrFun eq j)) ▸ hz
    · exact fun hx ↦ ⟨x,hx,rfl⟩
  have eq : extendVec (n := n) e.toRingHom '' (planeFieldPoints E U : Set (Vec E n)) =
      (planeFieldPoints E V : Set (Vec E n)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change extendVec (algebraMap E (Alg K)) (extendVec e.toRingHom z) ∈ V
      rw [cm,mg]; exact hz
    · intro hx
      let z := extendVec e.symm.toRingHom x
      have ez : extendVec e.toRingHom z = x := funext fun i ↦ e.apply_symm_apply (x i)
      refine ⟨z,?_,ez⟩
      change extendVec (algebraMap E (Alg K)) z ∈ U
      rw [← mg,← cm,ez]; exact hx
  rw [geometricPlaneHeight_eq U E (h 0),geometricPlaneHeight_eq V E (h 1)]
  exact congrArg (fun v : ℝ ↦ v^((finrank K E:ℝ)⁻¹)) (planeHeight_of_ringEquiv e.toRingEquiv _ _ eq).symm

end DimensionGrowth
