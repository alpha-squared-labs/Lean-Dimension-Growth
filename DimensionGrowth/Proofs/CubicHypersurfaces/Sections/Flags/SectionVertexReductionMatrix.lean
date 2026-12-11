/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.OriginalHyperplaneReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TangentPolarTests
import Mathlib.Combinatorics.Nullstellensatz

/-! Integral equations for the section vertex which commute with every
residue realization. A good normal pivot identifies the hyperplane
with the image of its tangent projection. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def vertexGridProjection {R : Type} [CommRing R] {n : ℕ} (a : Vec R n) (i : Fin n)
    (u : Fin n → Fin 3) (j : Fin n) : R :=
  a i * (u j).val - (∑ l, ((u l).val:R)*a l) * ((Pi.single i (1:R) : Vec R n) j)

def vertexReductionMatrix {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (a : Vec R n) (i : Fin n) :
    Matrix (Fin (Fintype.card (Fin n → Fin 3)+1)) (Fin n) R :=
  Matrix.of (Fin.cons a (fun v j ↦ eval (vertexGridProjection a i ((Fintype.equivFin _).symm v)) (pderiv j F)))

theorem vertexReductionMatrix_map {R k : Type} [CommRing R] [CommRing k] {n : ℕ}
    (φ : R →+* k) (F : Poly R n) (a : Vec R n) (i : Fin n) :
    (vertexReductionMatrix F a i).map φ=vertexReductionMatrix (MvPolynomial.map φ F) (φ ∘ a) i := by
  have coordinates (u : Fin n → Fin 3) : φ ∘ vertexGridProjection a i u=vertexGridProjection (φ ∘ a) i u := by
    funext j
    by_cases h : i=j <;> simp [vertexGridProjection,h,Ne.symm]
  ext t j
  refine Fin.cases rfl (fun v ↦ ?_) t
  change φ (eval _ (pderiv j F)) = eval _ (pderiv j (MvPolynomial.map φ F))
  rw [MvPolynomial.map_eval,pderiv_map,coordinates]

private theorem cubicGrid_injective {k : Type} [Field k] [NeZero (2:k)] :
    Function.Injective (fun i : Fin 3 ↦ (i.val:k)) := by
  intro i j eq
  have two : (2:k)≠1 := fun h ↦ one_ne_zero (by linear_combination h)
  fin_cases i <;> fin_cases j <;> first | rfl |
    (exfalso; norm_num [NeZero.ne (2:k),two,Ne.symm] at eq)

private theorem quadraticGrid_vanish {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} (P : Poly k n)
    (small : P.totalDegree ≤ 2) (van : ∀ u : Fin n → Fin 3, eval (quadraticGridPoint u) P=0) : P=0 := by
  let T := Finset.univ.image (fun i : Fin 3 ↦ (i.val:k))
  have count : T.card=3 := by rw [Finset.card_image_of_injective _ cubicGrid_injective]; simp
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ T) (fun i ↦ count ▸
    Nat.lt_succ_of_le ((P.degreeOf_le_totalDegree i).trans small)) ?_
  intro x hx
  choose u _ vals using fun i ↦ Finset.mem_image.mp (hx i)
  exact (funext vals : quadraticGridPoint u=x) ▸ van u

/-- The first row is the actual normal. The other rows are gradients
on its projected quadratic grid. Their common kernel equals the
vertex, also in every residue characteristic greater than two. -/
theorem vertexReductionMatrix_kernel {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (a : Vec k n) (i : Fin n) (pivot : a i≠0) :
    (vertexReductionMatrix F a i).mulVecLin.ker=sectionVertexSpace F (dotProductEquiv k _ a).ker := by
  let T := tangentDirectionMap a i
  have atGrid (u : Fin n → Fin 3) : vertexGridProjection a i u=T (quadraticGridPoint u) := by
    rw [show T=_ from rfl,tangentDirectionMap_apply]
    rfl
  have evalRow (u : Fin n → Fin 3) (x : Vec k n) :
      (fun j ↦ eval (vertexGridProjection a i u) (pderiv j F)) ⬝ᵥ x =
        eval (T (quadraticGridPoint u)) (polar F x) := by
    rw [atGrid,eval_polar_eq_dot_gradient,dotProduct_comm]
    rfl
  ext x
  constructor
  · intro hx
    have rows : (vertexReductionMatrix F a i) *ᵥ x=0 := hx
    refine ⟨congrFun rows 0,?_⟩
    intro y hy
    have z : linearPullback T (polar F x)=0 := by
      apply quadraticGrid_vanish _ (homogeneous_linearPullback T (cubicPolar_homogeneous hom x)).totalDegree_le
      intro u
      rw [eval_linearPullback,←evalRow]
      have h := congrFun rows ((Fintype.equivFin _ u).succ)
      simpa [vertexReductionMatrix,mulVec] using h
    have inside : dot y a=0 := (dotProduct_comm ..).trans (show a ⬝ᵥ y=0 from hy)
    have same : T y=a i • y := by rw [show T=_ from rfl,tangentDirectionMap_apply,inside,zero_smul,sub_zero]
    have test := eval_linearPullback T y (polar F x)
    rw [z,map_zero,same,(cubicPolar_homogeneous hom x).eval_smul] at test
    exact (mul_eq_zero.mp test.symm).resolve_left (pow_ne_zero _ pivot)
  · intro hx
    apply funext
    refine Fin.cases (show a ⬝ᵥ x=0 from hx.1) (fun v ↦ ?_)
    let u := (Fintype.equivFin _).symm v
    change (fun j ↦ eval (vertexGridProjection a i u) (pderiv j F)) ⬝ᵥ x=0
    rw [evalRow]
    exact hx.2 _ ((dotProduct_comm ..).trans (tangentDirection_orthogonal a i _))

end DimensionGrowth
