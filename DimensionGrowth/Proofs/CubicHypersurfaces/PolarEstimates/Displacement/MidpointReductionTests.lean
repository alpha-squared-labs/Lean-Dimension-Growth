/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionTests
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionTests
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexRankCertificate

/-! Specialization at a specified displacement in the polar pencil estimates in singular
codimension four. The midpoint equations are homogenized in the original point coordinates,
including the coordinate at infinity, before taking Jacobian minors. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- These three quantities determine the tests for membership in the
cubic, the rank-two locus, and every exceptional midpoint locus. -/
def polarShiftData {k : Type} [Field k] {n : ℕ} (F : Poly k n) (h : Vec k n) :
    Prop × ℕ × WithBot ℕ∞ :=
  (eval h F = 0, (hessian F h).rank, affineDim (singularCI (midpoint F h)))

private def integralMidpoint {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (h : Vec R n) :
    Fin 2 → Poly R (n+1) :=
  let z := X (Fin.last n)
  let ι := rename (R := R) (Fin.castAdd 1)
  ![C (4:R) * ι (∑ i, C (h i) * pderiv i F) + C (eval h F) * z^2,
    C (4:R) * ι F + ι (∑ i, C (eval h (pderiv i F)) * X i) * z^2]

private theorem integralMidpoint_map {R k : Type} [CommRing R] [Field k] {n : ℕ}
    (φ : R →+* k) (four : (4:k) ≠ 0) (F : Poly R n) (h : Vec R n) :
    (fun i ↦ map φ (integralMidpoint F h i)) =
      fun i ↦ C (4:k) * midpoint (map φ F) (φ ∘ h) i := by
  let g := map φ F
  let u := φ ∘ h
  have cancel (a : k) : (4:k)*(a/4)=a := by field_simp
  have linear : C (4:k) * linForm (fun i ↦ eval u (pderiv i g)/4) =
      ∑ i, C (eval u (pderiv i g)) * X i := by
    simp only [linForm,Finset.mul_sum,←mul_assoc,←C_mul,cancel]
  let ι := rename (R := k) (Fin.castAdd 1 : Fin n → Fin (n+1))
  have rl := congrArg ι linear
  rw [map_mul,show ι (C (4:k)) = C 4 from rename_C ..] at rl
  have mappedPolar : map φ (∑ i, C (h i)*pderiv i F) = polar g u := by
    simp [g,u,polar,smul_eq_C_mul,pderiv_map]
  have mappedLinear : map φ (∑ i, C (eval h (pderiv i F))*X i) =
      ∑ i, C (eval u (pderiv i g))*X i := by
    simp only [g,u,map_sum,map_mul,map_C,map_X,map_eval φ,pderiv_map]
  funext i
  fin_cases i
  · change map φ (C (4:R)*rename (Fin.castAdd 1) (∑ i,C (h i)*pderiv i F) +
        C (eval h F)*X (Fin.last n)^2) =
      C (4:k)*(ι (polar g u)+C (eval u g/4)*X (Fin.last n)^2)
    rw [map_add,map_mul,map_mul,map_rename,mappedPolar,map_C,map_ofNat,map_C,map_eval φ,map_pow,map_X,
      mul_add,←mul_assoc,←C_mul,cancel]
  · change map φ (C (4:R)*rename (Fin.castAdd 1) F +
        rename (Fin.castAdd 1) (∑ i,C (eval h (pderiv i F))*X i)*X (Fin.last n)^2) =
      C (4:k)*(ι g+ι (linForm (fun i ↦ eval u (pderiv i g)/4))*X (Fin.last n)^2)
    rw [map_add,map_mul,map_mul,map_C,map_ofNat,map_rename,map_rename,mappedLinear,map_pow,map_X,
      mul_add,←mul_assoc,rl]

theorem singularCI_commonScalar {k : Type} [Field k] {n r : ℕ}
    {c : k} (nz : c ≠ 0) (P : Fin r → Poly k n) :
    singularCI (fun i ↦ C c * P i) = singularCI P := by
  ext x
  have jac : jacobian (fun i ↦ C c * P i) x = c • jacobian P x := by
    ext i j
    simp [jacobian]
  simp [singularCI,jac,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz),nz]

/-- For a cubic and displacement in an arbitrary coefficient ring, a
finite set of tests determines the three geometric quantities after
mapping to any algebraically closed field of characteristic different
from two.  In particular the tests see singular points at infinity. -/
theorem midpointShift_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (h : Vec R n) :
    ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (4:k) ≠ 0 → (4:l) ≠ 0 →
      (∀ t∈T, φ t=0 ↔ ψ t=0) →
      polarShiftData (map φ F) (φ ∘ h) = polarShiftData (map ψ F) (ψ ∘ h) := by
  let M : Mat R n := .of fun i j ↦ eval h (pderiv i (pderiv j F))
  obtain ⟨A,rank⟩ := matrix_reductionTests M
  obtain ⟨s,G,realize⟩ := singularSystemEquations (integralMidpoint F h)
  obtain ⟨B,dim⟩ := chartAffineDim_reductionTests 1 G
  refine ⟨insert (eval h F) (A ∪ B),?_⟩
  intro k l _ _ _ _ φ ψ nk nl same
  have mh {E : Type} [Field E] (ι : R →+* E) : M.map ι = hessian (map ι F) (ι ∘ h) := by
    ext i j
    simp [M,hessian,map_eval,pderiv_map]
  have a (t) (ht : t∈A) := same t (Finset.mem_insert_of_mem (Finset.mem_union_left B ht))
  have rk := le_antisymm (rank k l φ ψ (fun t ht ↦ mt (a t ht).mpr))
    (rank l k ψ φ (fun t ht ↦ mt (a t ht).mp))
  rw [mh,mh] at rk
  have eq := dim k l φ ψ (fun t ht ↦ same t (Finset.mem_insert_of_mem (Finset.mem_union_right A ht)))
  rw [realize k φ,realize l ψ,integralMidpoint_map φ nk,integralMidpoint_map ψ nl,
    singularCI_commonScalar nk,singularCI_commonScalar nl] at eq
  have zero := same _ (Finset.mem_insert_self ..)
  rw [map_eval,map_eval] at zero
  exact Prod.ext (propext zero) (Prod.ext rk eq)

end DimensionGrowth
