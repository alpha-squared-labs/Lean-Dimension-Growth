/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicPlaneHeight
import Mathlib.Tactic

/-! Retain the evaluation identity from planeQuadric_chow and the
original normal from rankThreeDegreeTwoCurve_isConic. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.SharpConic
variable {k : Type} [Field k]
private theorem contraction_map {E : Type} [Field E] (ι : k →+* E) (y : Vec k 4) :
    (pluckerContraction y).map ι = pluckerContraction (ι ∘ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pluckerContraction]

private theorem relation_zero (v w : Vec k 4) : eval (pluckerSix v w) (pluckerRelation k) = 0 := by
  simp [pluckerRelation,pluckerSix]
  ring

theorem withValues {K : Type} [Field K] [CharZero K] (y : Vec K 4) (Q : Poly K 4)
    (hom : Q.IsHomogeneous 2) (ny : y ≠ 0)
    (proper : ∃ u : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) u = 0 ∧ eval u (geometric Q) ≠ 0) :
    ∃ Ψ : Poly K 6, represents y Q Ψ ∧ chowConic (K := K)
      {z | dot (algebraMap K (Alg K) ∘ y) z = 0 ∧ eval z (geometric Q) = 0} Ψ := by
  let L := (pluckerContraction y).mulVecLin
  let P := linearPullback L Q
  let Ψ := P - C (P.coeff pluckerMixedIndex) * pluckerRelation K
  let ι := algebraMap K (Alg K)
  have rel : MvPolynomial.map ι (pluckerRelation K) = pluckerRelation (Alg K) := by simp [pluckerRelation]
  have base : L.toMatrix'.map ι = pluckerContraction (ι ∘ y) := by simpa [L] using contraction_map ι y
  have value (v w : Vec (Alg K) 4) : eval (pluckerSix v w) (MvPolynomial.map ι Ψ) =
      eval (dot (ι ∘ y) v • w - dot (ι ∘ y) w • v) (geometric Q) := by
    simp only [Ψ,map_sub,map_mul,rel,relation_zero,mul_zero,sub_zero,P,linearPullback_baseChange,base,
      eval_linearPullback,Matrix.mulVecLin_apply,pluckerContraction_value]
    rfl
  refine ⟨Ψ,?_,(homogeneous_linearPullback L hom).sub (pluckerRelation_homogeneous.C_mul _),?_,?_,?_⟩
  · intro v w
    simp only [Ψ,map_sub,map_mul,relation_zero,mul_zero,sub_zero,P,
      eval_linearPullback,L,Matrix.mulVecLin_apply,pluckerContraction_value]
  · obtain ⟨u,hu,nu⟩ := proper
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact ny (funext h)
    let v : Vec (Alg K) 4 := Pi.single i 1
    have hv : dot (ι ∘ y) v = ι (y i) := by simp [v,dot,Pi.single_apply,mul_ite]
    intro zero
    have ev := value v u
    have gh : (geometric Q).IsHomogeneous 2 := hom.map ι
    rw [zero,map_zero,map_zero,hu,zero_smul,sub_zero,hv,gh.eval_smul] at ev
    exact mul_ne_zero (pow_ne_zero _ (fun hz ↦ hi (ι.injective (hz.trans ι.map_zero.symm)))) nu ev.symm
  · change Ψ.coeff pluckerMixedIndex = 0
    simp [Ψ,coeff_C_mul,pluckerRelation_mixedCoeff]
  · intro v w ind
    change eval (pluckerSix v w) (MvPolynomial.map ι Ψ) = 0 ↔ _
    rw [value]
    exact planeQuadric_line_incidence _ _ (hom.map _) v w ind

theorem model (proj : Claim.finiteProjection)
    {K : Type} [Field K] [NumberField K] (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (degree : DimDegree I 1 2) (rank : finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3) :
    ∃ (y : Vec K 4) (Q : Poly K 4) (Ψ : Poly K 6), y ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      (∀ p ∈ idealPoints I, p ∈ linearPoints (plane y)) ∧
      represents y Q Ψ ∧
      (∀ z : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) z = 0 →
       eval z (geometric Q) = 0 → z ≠ 0 →
       LinearIndependent (Alg K) ![algebraMap K (Alg K) ∘ y,gradientAt (geometric Q) z]) ∧
      smoothConic (K := K) (zeroLocus (Alg K) I) ∧ chowConic (zeroLocus (Alg K) I) Ψ := by
  let E := Alg K
  let ι := algebraMap K E
  let S := zeroLocus E I
  have geom := degreeTwoCurve_geometricallyPrime I prime degree rank.ge
  obtain ⟨h,chooseMap⟩ := proj 3 2 (by decide)
  obtain ⟨_,_,chooseEq⟩ := chooseMap K
  obtain ⟨A,G,_,g,geometry,_⟩ := chooseEq I 1 prime geom degree
  obtain ⟨y,ny,hy⟩ := degreeTwoCurve_planeEquation I prime degree rank
  let L := (A.map (Int.castRingHom K)).mulVecLin
  let M := (A.map (Int.castRingHom E)).mulVecLin
  let Q := linearPullback L G
  have base : geometric Q = linearPullback M (geometric G) := by
    change MvPolynomial.map ι (linearPullback L G) = _
    rw [linearPullback_baseChange]
    have mat : L.toMatrix'.map ι = A.map (Int.castRingHom E) := by ext i j; simp [L]
    rw [mat]
    rfl
  have yne : ι ∘ y ≠ 0 := fun eq ↦ ny (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  have plane (z) (hz : z ∈ S) : dot (ι ∘ y) z = 0 := by
    have ev : aeval z (linForm y) = 0 := hz _ hy
    simpa [linForm,dot,ι,E] using ev
  have image : M '' S = {p | eval p (geometric G) = 0} := geometry.2.1
  obtain ⟨eq, proper, smooth⟩ := projectedPlaneConic_geometry S (ι ∘ y) yne M (geometric G) (g.1.map ι) g.2 plane image
  rw [← base] at eq proper smooth
  have hom : Q.IsHomogeneous 2 := homogeneous_linearPullback L g.1
  obtain ⟨Ψ,val,form⟩ := withValues y Q hom ny proper
  refine ⟨y,Q,Ψ,ny,hom,?_,val,?_,⟨y,Q,ny,hom,eq,smooth⟩,?_⟩
  · intro p hp
    have h := hp _ hy
    change dot y p.rep = 0
    simpa [dot,linForm] using h
  · intro z h1 h2
    exact smooth z (eq.symm ▸ (show z ∈ {x | dot (ι ∘ y) x = 0 ∧ eval x (geometric Q) = 0} from ⟨h1,h2⟩))
  · change chowConic S Ψ
    rw [eq]
    exact form

end DimensionGrowth.SharpConic
