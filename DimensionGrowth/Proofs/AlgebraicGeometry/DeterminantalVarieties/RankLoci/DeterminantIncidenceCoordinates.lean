/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneImages
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Degree and complexity of the matrix rank conditions in a fixed
affine frame, and estimates after projecting the frequency coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

def determinantLinearMatrix (T : Vec k n →ₗ[k] Mat k 3) : Mat (Poly k n) 3 := Matrix.of fun a b ↦
  functionalPolynomial ((LinearMap.proj b).comp ((LinearMap.proj a).comp T))

theorem determinantLinearMatrix_eval (T : Vec k n →ₗ[k] Mat k 3) (x : Vec k n) :
    (determinantLinearMatrix T).map (eval x)=T x :=
  Matrix.ext fun _ _ ↦ eval_functionalPolynomial _ x

theorem determinantLinearMatrix_degree (T : Vec k n →ₗ[k] Mat k 3) (i j) :
    (determinantLinearMatrix T i j).totalDegree≤1 := (functionalPolynomial_hom _).totalDegree_le

theorem determinantFrame_matrixProduct (M T : Mat (Poly k n) 3) (x : Vec k n) :
    (M*T).map (eval x)=M.map (eval x)*T.map (eval x) := Matrix.ext fun a b ↦ (eval x).map_matrix_mul M T a b

theorem determinantFrame_productDegree (A B : Mat (Poly k n) 3) {a b : ℕ}
    (aDeg : ∀ i j, (A i j).totalDegree≤a) (bDeg : ∀ i j, (B i j).totalDegree≤b) (i j) :
    ((A*B) i j).totalDegree≤a+b :=
  totalDegree_finsetSum_le fun s _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (aDeg i s) (bDeg s j))

theorem polynomialMatrix_rankLt_complexity (n h w r d : ℕ) : ∃ b, ∀ (k : Type) [Field k]
    (M : Matrix (Fin h) (Fin w) (Poly k n)), (∀ a b, (M a b).totalDegree≤d) →
    complexity {x : Vec k n | (M.map (eval x)).rank<r} b := by
  classical
  let I := (Fin r ↪ Fin h) × (Fin r ↪ Fin w)
  let b := Fintype.card I+r*d
  refine ⟨n+b+1,?_⟩
  intro k _ M deg
  let p (s : I) := (M.submatrix s.1 s.2).det
  let κ := Fintype.equivFin I
  let C : Chart k n := ⟨List.ofFn (p ∘ κ.symm),[]⟩
  have value (x : Vec k n) (s : I) : eval x (p s)=((M.map (eval x)).submatrix s.1 s.2).det :=
    (eval x).map_det _
  have bounds : C.bounded b := by
    refine ⟨by simp [C,b],?_⟩
    intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show g∈List.ofFn (p ∘ κ.symm) by simpa [C] using hg)
    have degree := totalDegree_det_le (M:=M.submatrix (κ.symm j).1 (κ.symm j).2) (d:=d) (fun a b ↦ deg _ _)
    exact (by simpa only [Fintype.card_fin] using degree :
      (p (κ.symm j)).totalDegree≤r*d) |>.trans (Nat.le_add_left ..)
  have set : {x : Vec k n | (M.map (eval x)).rank<r}=C.carrier := by
    ext x
    rw [show x∈C.carrier ↔ ∀ j,eval x (p (κ.symm j))=0 by simp [C,Chart.carrier]]
    change (M.map (eval x)).rank<r ↔ _
    rw [←not_le,flagFrame_rank_iff_minor]
    constructor
    · intro low j
      by_contra ne
      exact low ⟨(κ.symm j).1,(κ.symm j).2,(value _ _) ▸ ne⟩
    · rintro all ⟨a,b,ne⟩
      have zero := all (κ (a,b))
      rw [κ.symm_apply_apply,value] at zero
      exact ne zero
  exact set ▸ Chart.complexity_carrier bounds

theorem determinantFrame_rankLtComplexity (n r d : ℕ) : ∃ b, ∀ (k : Type) [Field k]
    (M : Mat (Poly k n) 3), (∀ a b, (M a b).totalDegree≤d) →
    complexity {x : Vec k n | (M.map (eval x)).rank<r} b :=
  polynomialMatrix_rankLt_complexity n 3 3 r d

theorem determinantFrame_linearImage (n m b : ℕ) : ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S : Set (Vec k n)) (T : Vec k n →ₗ[k] Vec k m), complexity S b →
    complexity (T '' S) c ∧ ∀ d : ℕ, dimAtMost S d → dimAtMost (T '' S) d := by
  obtain ⟨c,images⟩ := parametrizedImage_complexity n 0 m b 1
  refine ⟨c,?_⟩
  intro k _ _ S T budget
  let f (i : Fin m) := functionalPolynomial ((LinearMap.proj i).comp T)
  have eq : T '' S=parametrizedImage (a:=0) S f := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x,hx,0,?_⟩
      rw [show Fin.append x (0 : Vec k 0)=x from funext (fun i ↦ Fin.append_left x 0 i)]
      exact funext fun i ↦ eval_functionalPolynomial _ _
    · rintro ⟨x,hx,s,rfl⟩
      refine ⟨x,hx,?_⟩
      rw [show Fin.append x s=x from funext (fun i ↦ Fin.append_left x s i)]
      exact funext fun i ↦ (eval_functionalPolynomial ((LinearMap.proj i).comp T) x).symm
  rw [eq]
  refine ⟨images k S f budget (fun _ ↦ (functionalPolynomial_hom _).totalDegree_le),fun d dim ↦ ?_⟩
  apply dimAtMost_of_affineDim_le
  simpa only [Nat.cast_zero,add_zero] using (parametrizedImage_dimension (a:=0) S f).trans
    (add_le_add_left (affineDim_le_of_dimAtMost dim) 0)

end DimensionGrowth
