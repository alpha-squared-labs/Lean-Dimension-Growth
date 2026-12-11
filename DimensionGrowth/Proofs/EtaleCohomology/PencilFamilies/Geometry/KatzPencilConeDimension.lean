/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilSpecialization
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionSpecialization
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Katz's pencil over geometric extension fields. A uniform dimension bound for
the cones over the algebraic closure persists at points with transcendental parameter. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz.ProjectivePencil
variable {k E : Type} [Field k] [Field E] [IsAlgClosed E]

/-- Every finite set of equality and inequality tests at a geometric point of
the parameter line is realized at a point over the algebraic closure of k. -/
theorem polynomialTests_geometricPoint (h : Polynomial k →+* E) (H : Finset (Polynomial k)) :
    ∃ z : Alg k, ∀ p ∈ H, Polynomial.eval₂ (algebraMap k (Alg k)) z p = 0 ↔ h p = 0 := by
  classical
  let Z := H.filter fun p ↦ h p = 0
  let U := H.filter fun p ↦ h p ≠ 0
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  let enum := Z.equivFin.symm
  let u := ∏ p ∈ U, e p
  let G := fun i : Fin Z.card ↦ e (enum i).val
  let φ := h.comp Polynomial.C
  have evaluation (p : Polynomial k) :
      eval₂ φ (fun _ : Fin 1 ↦ h Polynomial.X) (e p) = h p := by
    rw [MvPolynomial.eval₂_const_uniqueAlgEquiv_symm]
    exact congrArg (fun g : Polynomial k →+* E ↦ g p)
      (show Polynomial.eval₂RingHom φ (h Polynomial.X) = h from Polynomial.ringHom_ext (fun _ ↦ Polynomial.eval₂_C ..) (Polynomial.eval₂_X ..))
  obtain ⟨T,test⟩ := chartSolubility_tests u G
  have point : ∃ x : Vec E 1, (∀ j, eval₂ φ x (G j) = 0) ∧ eval₂ φ x u ≠ 0 := by
    refine ⟨fun _ ↦ h Polynomial.X, fun j ↦ (evaluation _).trans (Finset.mem_filter.mp (enum j).property).2, ?_⟩
    change eval₂Hom φ _ (∏ p ∈ U, e p) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ fun he ↦ (Finset.mem_filter.mp hp).2 ((evaluation p).symm.trans he)
  obtain ⟨x,zero,unit⟩ := (test (Alg k) E (algebraMap k (Alg k)) φ (fun c _ ↦ by simp)).mpr point
  refine ⟨x default, fun p hp ↦ ?_⟩
  have ev (P : Polynomial k) : eval₂ (algebraMap k (Alg k)) x (e P) =
      Polynomial.eval₂ (algebraMap k (Alg k)) (x default) P := MvPolynomial.eval₂_uniqueAlgEquiv_symm
  by_cases hz : h p = 0
  · let j : Z := ⟨p,Finset.mem_filter.mpr ⟨hp,hz⟩⟩
    obtain ⟨i,hi⟩ := enum.surjective j
    have eq := zero i
    change eval₂ _ x (e (enum i).val) = 0 at eq
    rw [hi] at eq
    exact iff_of_true ((ev p).symm.trans eq) hz
  · change eval₂Hom _ x (∏ p ∈ U, e p) ≠ 0 at unit
    rw [map_prod, Finset.prod_ne_zero_iff] at unit
    exact iff_of_false (fun zero ↦ unit p (Finset.mem_filter.mpr ⟨hp,hz⟩) ((ev p).trans zero)) hz

/-- Agreement of a fixed dimension bound on all algebraic parameters implies
the same bound at every geometric point of the arithmetic line. -/
theorem coneDimension_geometricParameter {n r : ℕ} (G : Fin r → Poly (Polynomial k) n)
    (d : ℕ) (atPoint : ∀ z : Alg k, affineDim
      {x | ∀ j, eval₂ (Polynomial.eval₂RingHom (algebraMap k (Alg k)) z) x (G j) = 0} ≤ d)
    (h : Polynomial k →+* E) :
    affineDim {x | ∀ j, eval₂ h x (G j) = 0} ≤ d := by
  obtain ⟨T,test⟩ := chartDimension_reductionTests (1 : Poly (Polynomial k) n) G d
  obtain ⟨z,matchTests⟩ := polynomialTests_geometricPoint h T
  have bounds := test (Alg k) E (Polynomial.eval₂RingHom (algebraMap k (Alg k)) z) h matchTests
  simp only [eval₂_one,ne_eq,one_ne_zero,not_false_eq_true,and_true] at bounds
  exact affineDim_le_of_dimAtMost (bounds.mp (dimAtMost_of_affineDim_le _ (atPoint z)))

end DimensionGrowth.Katz.ProjectivePencil
