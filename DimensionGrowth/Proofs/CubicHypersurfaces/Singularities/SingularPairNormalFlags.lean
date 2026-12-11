/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Every linear space of singular points of the same section carries
a transverse quadric flag. For an exchanged pair of spans, their
radicals are exchanged as well and their transverse ranks agree. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Recover the new normal flag from the actual transverse derivative.
The second space only has to consist of singular points of the section. -/
theorem normalFlag_of_tangentHyperplane {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)} (hd : finrank k H+1=n)
    (y : Vec k n) (ny : y≠0) (hyper : (H : Set _)={v | dot y v=0})
    (P : Submodule k (Vec k n)) (inside : P≤H) (sing : ∀ x∈P, ∀ v∈H, eval x (polar F v)=0) :
    ∃ (B : Submodule k (Vec k n)) (r' : ℕ), normalFlag F B P H r' := by
  obtain ⟨j,nj⟩ : ∃ j, y j≠0 := by contrapose! ny; exact funext ny
  let D := pderiv j F
  let M := quadricHessian k n D
  let a := (2*y j)⁻¹
  let Q := a • M
  let B := restrictedMatrixRadical Q P
  have le : B≤P := inf_le_left
  obtain ⟨sym,_,values⟩ := quadricHessian_spec (show D.IsHomogeneous 2 from hom.pderiv)
  have evaluate (x : Vec k n) : quad Q x=eval x D/(y j) := by
    change x ⬝ᵥ (a • M) *ᵥ x=_
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show x ⬝ᵥ M *ᵥ x=2*eval x D from values x]
    dsimp [a]
    field_simp [NeZero.ne (2:k)]
  refine ⟨B,finrank k P-finrank k B,le,inside,hd,y,Q,ny,?_,hyper,?_,?_,by have := Submodule.finrank_mono le; omega⟩
  · exact sym.smul a
  · intro x hx i
    let d : Vec k n := y j • Pi.single i 1-y i • Pi.single j 1
    have inH : d∈H := by
      apply (Set.ext_iff.mp hyper d).mpr
      change y ⬝ᵥ (y j • Pi.single i 1-y i • Pi.single j 1)=0
      simp only [dotProduct_sub,dotProduct_smul,dotProduct_single_one,smul_eq_mul]
      ring
    have zero := sing x hx d inH
    rw [eval_polar_eq_dot_gradient] at zero
    change (y j • Pi.single i 1-y i • Pi.single j 1) ⬝ᵥ gradientAt F x=0 at zero
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,single_one_dotProduct,single_one_dotProduct,
      smul_eq_mul,smul_eq_mul,sub_eq_zero] at zero
    rw [evaluate]
    change gradientAt F x i=gradientAt F x j/y j*y i
    field_simp [nj]
    linear_combination zero
  · exact Set.ext (mem_restrictedMatrixRadical Q P)

theorem normalFlag_of_sectionSingularPlane {k : Type} [Field k] [CharZero k] {n r : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H r)
    (P : Submodule k (Vec k n)) (inside : P≤H) (sing : ∀ x∈P, ∀ v∈H, eval x (polar F v)=0) :
    ∃ (B : Submodule k (Vec k n)) (r' : ℕ), normalFlag F B P H r' := by
  obtain ⟨_,_,hd,y,_,ny,_,hyper,_,_,_⟩ := flag
  exact normalFlag_of_tangentHyperplane hom hd y ny hyper P inside sing

/-- Permuting two normal spans for a common section permutes their
radicals. If the spans are exchanged, the two transverse ranks agree. -/
theorem normalFlags_radicals_exchange {K : Type} [Field K] [CharZero K] {n R R' : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {A A' S S' H : Submodule (Alg K) (Vec (Alg K) n)}
    (first : normalFlag (geometric F) A S H R) (second : normalFlag (geometric F) A' S' H R')
    (σ : Alg K ≃ₐ[K] Alg K) (move : geometricPlaneAction n σ S=S') (back : geometricPlaneAction n σ S'=S) :
    geometricPlaneAction n σ A=A' ∧ geometricPlaneAction n σ A'=A ∧ R=R' := by
  obtain ⟨j,rad⟩ := normalFlags_commonTransverseMatrix F hom H first.2.2.1
  have aa : geometricPlaneAction n σ A=A' := by
    rw [rad A S R first,restrictedMatrixRadical_conjugate,move,←rad A' S' R' second]
  have bb : geometricPlaneAction n σ A'=A := by
    rw [rad A' S' R' second,restrictedMatrixRadical_conjugate,back,←rad A S R first]
  have dS := geometricPlaneAction_finrank σ S
  have dA := geometricPlaneAction_finrank σ A
  rw [move] at dS
  rw [aa] at dA
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := second
  exact ⟨aa,bb,by omega⟩

end DimensionGrowth
