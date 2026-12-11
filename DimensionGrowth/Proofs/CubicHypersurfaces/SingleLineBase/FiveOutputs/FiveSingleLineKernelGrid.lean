/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFreeKernels
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFreeKernels
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import all DimensionGrowth.Proofs.Arithmetic.Divisibility.DivisibilityResultant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Two explicit families of singular conics span the five-dimensional
coefficient space. Both families can be sampled on the original grid
0 through 9 while a specified rank-seven Hessian minor stays nonzero. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

def kernelCoefficients {R : Type*} [CommRing R] (t : Bool) (z : Vec R 3) : Vec R 5 :=
  let x := z 0
  let y := z 1
  let s := z 2
  if t then ![y*s,-(x*s),0,-(x*y),x*x] else ![y*y,-(x*y+x*y),x*x,0,0]

omit [CharZero k] in
theorem kernelCoefficients_gradient (t : Bool) (z : Vec k 3) :
    freeGradient z (kernelCoefficients t z)=0 := by
  funext i
  cases t <;> fin_cases i <;> simp [kernelCoefficients,freeGradient,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

omit [CharZero k] in
private theorem kernelCoefficients_degree (t : Bool) (i : Fin 5) :
    (kernelCoefficients t (X (R:=k)) i).totalDegree≤2 := by
  have product (a b : Fin 3) : ((X a*X b : Poly k 3)).totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have negative (a b : Fin 3) : (-(X a*X b : Poly k 3)).totalDegree≤2 := by rw [totalDegree_neg];exact product ..
  have twice : (-(X 0*X 1+X 0*X 1 : Poly k 3)).totalDegree≤2 := by
    rw [totalDegree_neg]
    exact (totalDegree_add ..).trans (max_le (product ..) (product ..))
  have origin : (0 : Poly k 3).totalDegree≤2 := by simp
  cases t <;> fin_cases i
  · exact product 1 1
  · exact twice
  · exact product 0 0
  · exact origin
  · exact origin
  · exact product 1 2
  · exact negative 0 2
  · exact origin
  · exact negative 0 1
  · exact product 0 0

private theorem kernelCoefficients_detect {a : Vec k 5}
    (van : ∀ t (z : Vec k 3),a ⬝ᵥ kernelCoefficients t z=0) : a=0 := by
  have v (t : Bool) (x y z : k) := van t ![x,y,z]
  simp only [kernelCoefficients,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at v
  have a₂ : a 2=0 := by simpa [dotProduct,Fin.sum_univ_succ] using v false 1 0 0
  have a₀ : a 0=0 := by simpa [dotProduct,Fin.sum_univ_succ] using v false 0 1 0
  have a₁ : a 1=0 := by
    have h := v false 1 1 0
    simp [dotProduct,Fin.sum_univ_succ,a₀,a₂] at h
    exact h
  have a₄ : a 4=0 := by simpa [dotProduct,Fin.sum_univ_succ] using v true 1 0 0
  have a₃ : a 3=0 := by simpa [dotProduct,Fin.sum_univ_succ,a₄] using v true 1 1 0
  funext i
  fin_cases i <;> assumption

/-- The image of the two kernel vectors at good points of the original
ten-value grid spans the entire free coefficient space. -/
theorem kernelCoefficients_grid (N : Vec k n →ₗ[k] Vec k 3) (onto : Function.Surjective N)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (existsRank : ∃ p,7≤(hessian F p).rank) :
    let point (g : Fin n → Fin 10) : Vec k n := fun i ↦ (g i).val
    let I := {g : Fin n → Fin 10 // 7≤(hessian F (point g)).rank}
    Submodule.span k (Set.range (fun i : I × Bool ↦ kernelCoefficients i.2 (N (point i.1.val))))=⊤ := by
  classical
  intro point I
  let V (i : I × Bool) := kernelCoefficients i.2 (N (point i.1.val))
  obtain ⟨p,rank⟩ := existsRank
  obtain ⟨rows,cols,det⟩ := (flagFrame_rank_iff_minor _ _).mp rank
  let D := hessianMinorPolynomial F rows cols
  have nz : D≠0 := fun h ↦ det (by rw [←hessianMinor_eval,show hessianMinorPolynomial F rows cols=0 from h,map_zero])
  have degree : D.totalDegree≤7 := by
    apply (determinant_totalDegree _ (d:=1) _).trans (by decide)
    intro i j
    exact (show (pderiv (rows i) (pderiv (cols j) F)).IsHomogeneous 1 from hom.pderiv.pderiv).totalDegree_le
  by_contra small
  obtain ⟨f,nf,inside⟩ := (Submodule.span k (Set.range V)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr small)
  let a := (dotProductEquiv k (Fin 5)).symm f
  have evalF (v : Vec k 5) : f v=a ⬝ᵥ v := congrArg (fun l : Module.Dual k (Vec k 5) ↦ l v)
    ((dotProductEquiv k (Fin 5)).apply_symm_apply f).symm
  have zeroA : a=0 := kernelCoefficients_detect fun t z ↦ by
    let Q : Poly k 3 := ∑ i,C (a i)*kernelCoefficients t X i
    have values (w : Vec k 3) : eval w Q=a ⬝ᵥ kernelCoefficients t w := by
      simp only [Q,map_sum,map_mul,eval_C,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      cases t <;> fin_cases i <;> simp [kernelCoefficients]
    let P := linearPullback N Q
    have dead : D*P=0 := by
      by_contra ne
      have bound : P.totalDegree≤2 := (linearPullback_totalDegree_le N Q).trans (totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_mul ..).trans (by simpa using kernelCoefficients_degree (k:=k) t i))
      obtain ⟨g,hit⟩ := boundedPolynomialValue (D*P) ne ((totalDegree_mul ..).trans
        (show D.totalDegree+P.totalDegree≤9 by omega))
      rw [map_mul] at hit
      have nd : eval (point g) D≠0 := left_ne_zero_of_mul hit
      have rk : 7≤(hessian F (point g)).rank := (flagFrame_rank_iff_minor _ 7).mpr
        ⟨rows,cols,fun h ↦ nd ((hessianMinor_eval ..).trans h)⟩
      have dz : f (V (⟨g,rk⟩,t))=0 := inside (Submodule.subset_span (Set.mem_range_self _))
      apply right_ne_zero_of_mul hit
      change eval (point g) (linearPullback N Q)=0
      rw [eval_linearPullback,values,←evalF]
      exact dz
    obtain ⟨x,hx⟩ := onto z
    have v := congrArg (eval x) ((mul_eq_zero.mp dead).resolve_left nz)
    rwa [show P=linearPullback N Q from rfl,eval_linearPullback,hx,values,map_zero] at v
  apply nf
  exact LinearMap.ext fun x ↦ (evalF x).trans (by rw [zeroA,zero_dotProduct];rfl)

end DimensionGrowth.FiveSingleLine
