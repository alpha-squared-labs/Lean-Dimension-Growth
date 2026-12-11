/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.IndependentCoordinateDifferentials
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SpanningSingularQuadrics
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! The differential of every equation of an integral affine set
annihilates its generic tangent directions. Rank under specialization
can be compared directly through minors in the original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial KaehlerDifferential
namespace DimensionGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}

theorem differential_aeval_coordinates (x : Vec L n) (f : Poly k n) :
    D k L (aeval x f) = ∑ i,aeval x (pderiv i f) • D k L (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [map_add,add_smul,Finset.sum_add_distrib,hf,hg]
  | mul_X f j hf =>
    have term (i : Fin n) : aeval x (pderiv i (f * X j)) • D k L (x i) =
        x j • (aeval x (pderiv i f) • D k L (x i)) +
          (if j=i then aeval x f • D k L (x i) else 0) := by
      by_cases h : j=i <;> simp [Derivation.leibniz,pderiv_X,h,
        add_smul,smul_smul,smul_eq_mul,add_comm]
    simp_rw [term]
    rw [map_mul,aeval_X,Derivation.leibniz,hf,Finset.sum_add_distrib,← Finset.smul_sum]
    simp [add_comm]

@[expose] def genericGradient (x : Vec L n) (f : Poly k n) : Vec L n :=
  fun i ↦ aeval x (pderiv i f)

@[expose] def conormalSpan (x : Vec L n) (W : Submodule k (Poly k n)) :
    Submodule L (Vec L n) := Submodule.span L (genericGradient (k := k) x '' (W : Set (Poly k n)))

/-- The gradients of any subspace of equations have generic rank at
most n−d when d of the coordinate functions are independent. -/
theorem conormalSpan_finrank [CharZero k] (x : Vec L n) (W : Submodule k (Poly k n))
    (van : ∀ f ∈ W, aeval x f = 0) {d : ℕ} (a : Fin d → Fin n)
    (ind : AlgebraicIndependent k (x ∘ a)) : finrank L (conormalSpan x W) + d ≤ n := by
  let T := Fintype.linearCombination L fun i ↦ D k L (x i)
  have sub : conormalSpan x W ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change (∑ i,aeval x (pderiv i f) • D k L (x i))=0
    rw [← differential_aeval_coordinates,van f hf,map_zero]
  have indep : LinearIndependent L (fun i ↦ D k L (x (a i))) := independentCoordinate_differentials ind
  have image : Submodule.span L (Set.range fun i ↦ D k L (x (a i))) ≤ T.range := by
    rw [show T.range=_ from Fintype.range_linearCombination ..]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨a i,rfl⟩)
  have size := Submodule.finrank_mono image
  rw [finrank_span_eq_card indep,Fintype.card_fin] at size
  have r := T.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at r
  exact (Nat.add_le_add (Submodule.finrank_mono sub) size).trans_eq ((Nat.add_comm ..).trans r)

omit [Algebra k L] in
/-- A minor nonzero after evaluation was already nonzero in the
function field. This works for every point of the set. -/
theorem matrix_rank_specialization {R : Type} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (η : R →+* L) (p : R →+* k)
    (special : ∀ f, η f=0 → p f=0) : (M.map p).rank ≤ (M.map η).rank := by
  obtain ⟨r,c,nz⟩ := (flagFrame_rank_iff_minor (M.map p) _).mp le_rfl
  apply (flagFrame_rank_iff_minor (M.map η) _).mpr
  refine ⟨r,c,?_⟩
  rw [← η.map_det_submatrix]
  rw [← p.map_det_submatrix] at nz
  exact fun h ↦ nz (special _ h)

end DimensionGrowth
