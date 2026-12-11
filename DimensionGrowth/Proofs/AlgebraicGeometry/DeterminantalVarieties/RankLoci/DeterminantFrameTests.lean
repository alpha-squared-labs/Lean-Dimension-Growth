/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! Finite coefficient tests for a variable matrix frame.  Projection
preserves the entire vanishing pattern at a single frame, so rank minors
and polynomial identities can be imposed simultaneously. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- If the coefficient tests agree, every vanishing pattern of the
specified polynomials realized at one geometric point is also realized
at one point over the other algebraically closed field. -/
theorem polynomialFrame_specialization {R : Type} [CommRing R] {n : ℕ}
    (S : Finset (Poly R n)) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
      ∀ x : Vec k n, ∃ y : Vec l n, ∀ f ∈ S, eval₂ φ x f = 0 ↔ eval₂ ψ y f = 0 := by
  let I := ↥S
  let equations (Z : Finset I) (j : Fin (Fintype.card ↥Z)) : Poly R n :=
    ((Fintype.equivFin ↥Z).symm j).val.val
  let unitTest (Z : Finset I) : Poly R n := ∏ i ∈ Zᶜ, i.val
  choose H keep using fun Z : Finset I ↦ chartSolubility_tests (unitTest Z) (equations Z)
  refine ⟨Finset.univ.biUnion H, ?_⟩
  intro k l _ _ _ _ φ ψ same x
  let Z : Finset I := Finset.univ.filter fun i ↦ eval₂ φ x i.val = 0
  have mem (i : I) : i ∈ Z ↔ eval₂ φ x i.val = 0 := by simp [Z]
  have nonzero {E : Type} [Field E] (ρ : R →+* E) (z : Vec E n) :
      eval₂ ρ z (unitTest Z) ≠ 0 ↔ ∀ i : I, i ∉ Z → eval₂ ρ z i.val ≠ 0 := by
    change eval₂Hom ρ z (∏ i ∈ Zᶜ, i.val) ≠ 0 ↔ _
    rw [map_prod, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_compl, coe_eval₂Hom]
  have atPoint : (∀ j, eval₂ φ x (equations Z j) = 0) ∧ eval₂ φ x (unitTest Z) ≠ 0 :=
    ⟨fun j ↦ (mem _).mp ((Fintype.equivFin ↥Z).symm j).property,
     (nonzero φ x).mpr fun i hi ↦ fun h ↦ hi ((mem i).mpr h)⟩
  obtain ⟨y, vanish, survives⟩ := (keep Z k l φ ψ
    (fun a ha ↦ same a (Finset.mem_biUnion.mpr ⟨Z, Finset.mem_univ _, ha⟩))).mp ⟨x, atPoint⟩
  refine ⟨y, ?_⟩
  intro f hf
  let i : I := ⟨f, hf⟩
  by_cases hi : i ∈ Z
  · have v := vanish ((Fintype.equivFin ↥Z) ⟨i, hi⟩)
    exact iff_of_true ((mem i).mp hi) (by simpa only [equations, Equiv.symm_apply_apply] using v)
  · exact iff_of_false (fun h ↦ hi ((mem i).mpr h)) ((nonzero ψ y).mp survives i hi)

/-- The same finite minors test the prescribed rank in every pair of
field specializations, including rank zero and the full rectangular rank. -/
theorem determinantFrame_rankTests {R : Type} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (r : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [Field l] (φ : R →+* k) (ψ : R →+* l),
      (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) → ((A.map φ).rank = r ↔ (A.map ψ).rank = r) := by
  let minors (s : ℕ) := Finset.univ.image fun p : (Fin s ↪ Fin m) × (Fin s ↪ Fin n) ↦
    (A.submatrix p.1 p.2).det
  refine ⟨minors r ∪ minors (r+1), ?_⟩
  intro k l _ _ φ ψ same
  have lower (s : ℕ) (inc : minors s ⊆ minors r ∪ minors (r+1)) :
      s ≤ (A.map φ).rank ↔ s ≤ (A.map ψ).rank := by
    rw [flagFrame_rank_iff_minor, flagFrame_rank_iff_minor]
    apply exists_congr; intro a
    apply exists_congr; intro b
    have h := not_congr (same _ (inc (Finset.mem_image_of_mem (s := Finset.univ)
      (fun p : (Fin s ↪ Fin m) × (Fin s ↪ Fin n) ↦ (A.submatrix p.1 p.2).det) (Finset.mem_univ (a,b)))))
    rw [show ((A.map φ).submatrix a b).det = φ (A.submatrix a b).det from (φ.map_det _).symm,
      show ((A.map ψ).submatrix a b).det = ψ (A.submatrix a b).det from (ψ.map_det _).symm]
    exact h
  have lo := lower r Finset.subset_union_left
  have hi := lower (r+1) Finset.subset_union_right
  omega

end DimensionGrowth
