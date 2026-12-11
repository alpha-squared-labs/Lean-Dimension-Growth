/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import Mathlib.FieldTheory.Galois.Infinite

/-! Descent of the intersection and sum of an actual two-element
Galois orbit, in the original coordinates. A fixed plane has fixed
normalized coordinates on any pivot chart defined over the prime field. -/

public noncomputable section
open Module
namespace DimensionGrowth

variable {K : Type} [Field K] [IsGalois K (Alg K)] {n : ℕ}

omit [IsGalois K (Alg K)] in
private theorem chart_image_aut {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (W : Vec (Alg K) (r*s)) (σ : Alg K ≃ₐ[K] Alg K) :
    extendVec (n := n) σ.toRingHom '' chartSection e W = chartSection e (extendVec σ.toRingHom W) := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact chartSection_extend _ e W v hv
  · intro hx
    have h := chartSection_extend σ.symm.toRingHom e _ x hx
    have inv : extendVec σ.symm.toRingHom (extendVec σ.toRingHom W) = W :=
      funext fun j ↦ σ.symm_apply_apply (W j)
    rw [inv] at h
    exact ⟨_,h,funext fun j ↦ σ.apply_symm_apply (x j)⟩

/-- A geometric plane fixed by every ground-field automorphism is
the scalar extension of its original ground-field points. The proof
uses uniqueness of the graph matrix and the fixed-field theorem. -/
theorem baseSpace_of_galoisStable (U : Submodule (Alg K) (Vec (Alg K) n))
    (stable : ∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (U : Set _) = (U : Set _)) :
    baseSpace (planeFieldPoints K U) = U := by
  classical
  let r := finrank (Alg K) U
  let s := n - r
  have rn : r ≤ n := (Submodule.finrank_le U).trans_eq (finrank_fin_fun _)
  obtain ⟨e,W,hU,_⟩ := subspace_frameChart (r := r) (s := s) (by dsimp [s]; omega) U rfl
  have chart : (U : Set _) = chartSection e W := hU ▸ chartSectionMap_range e W
  have fixed (σ : Alg K ≃ₐ[K] Alg K) : extendVec σ.toRingHom W = W :=
    chartSection_injective e ((chart_image_aut e W σ).symm.trans (chart ▸ stable σ))
  have overK (j) : W j ∈ Set.range (algebraMap K (Alg K)) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ ↦ congrFun (fixed σ) j)
  choose w hw using overK
  let P := LinearMap.range (chartSectionMap e w)
  have inU : baseSpace P ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [chart,← show extendVec (algebraMap K (Alg K)) w = W from funext hw]
    exact chartSection_extend _ e w x ((chartSectionMap_range e w).le hx)
  have equal : baseSpace P = U := Submodule.eq_of_le_of_finrank_eq inU
    ((baseSpace_finrank _).trans ((LinearMap.finrank_range_of_inj (chartSectionMap_injective e w)).trans
      (finrank_fin_fun K)))
  rw [← equal,show planeFieldPoints K (baseSpace P) = P from planeFieldPoints_extension _]

omit [IsGalois K (Alg K)] in
/-- Coordinatewise Galois action on the full lattice of geometric planes. -/
@[expose] def geometricPlaneAction (n : ℕ) (σ : Alg K ≃ₐ[K] Alg K) :
    Submodule (Alg K) (Vec (Alg K) n) ≃o Submodule (Alg K) (Vec (Alg K) n) :=
  letI : RingHomSurjective σ.toRingEquiv.toRingHom := ⟨σ.surjective⟩
  let f : Vec (Alg K) n →ₛₗ[σ.toRingEquiv.toRingHom] Vec (Alg K) n := {
    toFun := extendVec σ.toRingHom
    map_add' := fun u v ↦ funext fun j ↦ σ.map_add (u j) (v j)
    map_smul' := fun a u ↦ funext fun j ↦ σ.map_mul a (u j) }
  Submodule.orderIsoMapComapOfBijective f ⟨fun _ _ h ↦ funext fun j ↦ σ.injective (congrFun h j),
    fun x ↦ ⟨extendVec σ.symm.toRingHom x,funext fun j ↦ σ.apply_symm_apply (x j)⟩⟩

omit [IsGalois K (Alg K)] in
/-- Every automorphism permutes the two members of the named orbit. -/
theorem conjugatePlanes_action (U V : Submodule (Alg K) (Vec (Alg K) n)) (distinct : U ≠ V)
    (orbit : ∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (U : Set _) = (U : Set _) ∨
      extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _))
    (swaps : ∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _)) :
    ∀ σ, (geometricPlaneAction n σ U = U ∧ geometricPlaneAction n σ V = V) ∨
      (geometricPlaneAction n σ U = V ∧ geometricPlaneAction n σ V = U) := by
  let a := geometricPlaneAction (K := K) n
  have two (σ) : a σ U = U ∨ a σ U = V := by
    rcases orbit σ with u | v
    · exact Or.inl (SetLike.coe_injective u)
    · exact Or.inr (SetLike.coe_injective v)
  obtain ⟨τ,hτ⟩ := swaps
  have swapped : a τ U = V := SetLike.coe_injective hτ
  have both (σ) : (a σ U = U ∧ a σ V = V) ∨ (a σ U = V ∧ a σ V = U) := by
    have comp : a σ V = a (τ.trans σ) U := by
      rw [← swapped]
      apply SetLike.coe_injective
      change extendVec (n := n) σ.toRingHom '' (extendVec (n := n) τ.toRingHom '' (U : Set (Vec (Alg K) n))) = _
      rw [Set.image_image]
      rfl
    have other : a σ V = U ∨ a σ V = V := comp ▸ two (τ.trans σ)
    have ne := (a σ).injective.ne distinct
    rcases two σ with u | u <;> rcases other with v | v
    · exact (ne (u.trans v.symm)).elim
    · exact Or.inl ⟨u,v⟩
    · exact Or.inr ⟨u,v⟩
    · exact (ne (u.trans v.symm)).elim
  exact both

/-- An actual two-element Galois orbit descends in both lattice
operations, even though the two original subspaces need not descend. -/
theorem conjugatePlanes_descend (U V : Submodule (Alg K) (Vec (Alg K) n)) (distinct : U ≠ V)
    (orbit : ∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (U : Set _) = (U : Set _) ∨
      extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _))
    (swaps : ∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _)) :
    baseSpace (planeFieldPoints K (U ⊓ V)) = U ⊓ V ∧
      baseSpace (planeFieldPoints K (U ⊔ V)) = U ⊔ V := by
  let a := geometricPlaneAction (K := K) n
  have both := conjugatePlanes_action U V distinct orbit swaps
  constructor
  · apply baseSpace_of_galoisStable
    intro σ
    apply congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ (P : Set (Vec (Alg K) n)))
      (a₁ := a σ (U ⊓ V)) (a₂ := U ⊓ V)
    rw [(a σ).map_inf]
    rcases both σ with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [a,u,v,inf_comm]
  · apply baseSpace_of_galoisStable
    intro σ
    apply congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ (P : Set (Vec (Alg K) n)))
      (a₁ := a σ (U ⊔ V)) (a₂ := U ⊔ V)
    rw [(a σ).map_sup]
    rcases both σ with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [a,u,v,sup_comm]

/-- The pair of rational spaces and their height product in the
conjugate radical branch, from the orbit hypotheses used there. -/
theorem conjugatePlanes_descend_height {L : Type} [Field L] [NumberField L]
    (U V : Submodule (Alg L) (Vec (Alg L) n)) (distinct : U ≠ V)
    (orbit : ∀ σ : Alg L ≃ₐ[L] Alg L, extendVec (n := n) σ.toRingHom '' (U : Set _) = (U : Set _) ∨
      extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _))
    (swaps : ∃ σ : Alg L ≃ₐ[L] Alg L, extendVec (n := n) σ.toRingHom '' (U : Set _) = (V : Set _)) :
    ∃ I D : Submodule L (Vec L n), baseSpace I = U ⊓ V ∧ baseSpace D = U ⊔ V ∧
      planeHeight I * planeHeight D ≤ ((2*n).factorial:ℝ)^finrank ℚ L * geometricPlaneHeight L U^2 := by
  obtain ⟨infimum,sum⟩ := conjugatePlanes_descend U V distinct orbit swaps
  obtain ⟨σ,eq⟩ := swaps
  exact ⟨_,_,infimum,sum,conjugatePlanes_inf_mul_sup U V _ _ infimum sum σ eq⟩

end DimensionGrowth
