/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryBaseLine
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The seven quadratic coordinates of a projective base line and the
one-dimensional kernel of the six normal outputs. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Quadrics generating the degree-two ideal of the standard line. -/
def baseLineQuadraticValue (t : Vec k 4) : Vec k 7 :=
  ![t 0 ^ 2,t 0*t 1,t 1 ^ 2,t 0*t 2,t 0*t 3,t 1*t 2,t 1*t 3]

/-- The inclusion of the vector plane lying over the standard base line. -/
def baseLineCoordinates (k : Type) [Field k] : Vec k 2 →ₗ[k] Vec k 4 where
  toFun z := ![0,0,z 0,z 1]
  map_add' z w := by funext i; fin_cases i <;> simp
  map_smul' c z := by funext i; fin_cases i <;> simp

private theorem lineQuadricExpansion {Q : Poly k 4} (hom : Q.IsHomogeneous 2) :
    ∃ c : Vec k 7, ∀ t : Vec k 4, eval t Q = c ⬝ᵥ baseLineQuadraticValue t +
      eval (baseLineCoordinates k ![t 2,t 3]) Q := by
  let W := homogeneousSubmodule (Fin 4) k 1
  have inSquare : Q∈W*W := by
    rw [←pow_two,show W^2=_ from homogeneousSubmodule_one_pow k 2]
    exact hom
  apply Submodule.mul_induction_on (C:=fun P ↦ ∃ c : Vec k 7, ∀ t : Vec k 4,
    eval t P=c ⬝ᵥ baseLineQuadraticValue t+eval (baseLineCoordinates k ![t 2,t 3]) P) inSquare
  · intro A ha B hb
    obtain ⟨a,rfl⟩ := homogeneous_one ha
    obtain ⟨b,rfl⟩ := homogeneous_one hb
    refine ⟨![a 0*b 0,a 0*b 1+a 1*b 0,a 1*b 1,a 0*b 2+a 2*b 0,
      a 0*b 3+a 3*b 0,a 1*b 2+a 2*b 1,a 1*b 3+a 3*b 1],fun t ↦ ?_⟩
    simp [linForm,dotProduct,baseLineQuadraticValue,baseLineCoordinates,Fin.sum_univ_succ]
    ring
  · rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun t ↦ by rw [map_add,map_add,ha t,hb t,add_dotProduct]; ring⟩

private theorem baseLineCoordinateFrame (U : Submodule k (Vec k 4)) (two : finrank k U=2) :
    ∃ e : Vec k 4 ≃ₗ[k] Vec k 4, ∀ z : Vec k 2,e (baseLineCoordinates k z)∈U := by
  let J := baseLineCoordinates k
  have inj : Function.Injective J := by
    intro z w eq
    funext i
    fin_cases i
    · exact congrFun eq 2
    · exact congrFun eq 3
  let j := LinearEquiv.ofInjective J inj
  let b := (finBasisOfFinrankEq k U two).equivFun.symm
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans b)
  exact ⟨e,fun z ↦ (he (j z)) ▸ ((j.symm.trans b) (j z)).property⟩

/-- In coordinates adapted to the given base line every system of independent
quadratic outputs is a quotient of the seven products. Three scalar values
suffice to detect any polynomial relation of degree two. -/
theorem quaternary_baseLine_quotient_of_grid (S : Finset k) (size : 2<S.card) {f : ℕ} (M : NormalForms k 4 f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : linearPoints U⊆M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k f),
      Function.Surjective A ∧ finrank k A.ker+f=7 ∧
      (∀ z : Vec k 2,e (baseLineCoordinates k z)∈U) ∧ ∀ t,M.mapValue (e t)=A (baseLineQuadraticValue t) := by
  obtain ⟨e,frame⟩ := baseLineCoordinateFrame U two
  have vanish (z : Vec k 2) : M.mapValue (e (baseLineCoordinates k z))=0 := by
    let y := e (baseLineCoordinates k z)
    by_cases zero : y=0
    · change M.mapValue y=0
      rw [zero,M.quadraticValue_origin]
    let p := Projectivization.mk k y zero
    obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep k y zero
    have rep : (s:k) • y=p.rep := hs
    have inBase : p∈M.base := base (show p.rep∈U from rep ▸ U.smul_mem (s:k) (frame z))
    change M.mapValue p.rep=0 at inBase
    rw [←rep,M.quadraticValue_scale] at inBase
    exact (smul_eq_zero.mp inBase).resolve_left (pow_ne_zero _ s.ne_zero)
  let Q (i : Fin f) := linearPullback e.toLinearMap (M.outputs i)
  choose row expand using fun i ↦ lineQuadricExpansion (Q:=Q i) (homogeneous_linearPullback _ (M.quadratic i))
  let A := Matrix.of row
  have values (t) : M.mapValue (e t)=A *ᵥ baseLineQuadraticValue t := by
    funext i
    have eq := expand i t
    rw [show Q i=_ from rfl,eval_linearPullback,eval_linearPullback,
      show eval (e.toLinearMap (baseLineCoordinates k ![t 2,t 3])) (M.outputs i)=0 from congrFun (vanish _) i,add_zero] at eq
    exact eq
  have ind : LinearIndependent k A.row := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ Fintype.linearIndependent_iff.mp M.independent c ?_ i
    let P := ∑ j,c j • M.outputs j
    have hom : P.IsHomogeneous 2 := (homogeneousSubmodule (Fin 4) k 2).sum_mem
      fun i _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic i)
    apply eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S)
      (fun j ↦ ((P.degreeOf_le_totalDegree j).trans hom.totalDegree_le).trans_lt size)
    intro t _
    obtain ⟨u,rfl⟩ := e.surjective t
    have eq := congrArg (fun v : Vec k 7 ↦ v ⬝ᵥ baseLineQuadraticValue u) zero
    rw [sum_dotProduct,zero_dotProduct] at eq
    simpa only [P,map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,smul_dotProduct,smul_eq_mul,
      show ∀ j : Fin f, eval (e u) (M.outputs j)=A.row j ⬝ᵥ baseLineQuadraticValue u from
        fun j ↦ congrFun (values u) j] using eq
  have onto : Function.Surjective A.mulVecLin := ind.mulVec_surjective
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kerRank : finrank k A.mulVecLin.ker+f=7 := by omega
  exact ⟨e,A.mulVecLin,onto,kerRank,frame,values⟩

/-- In coordinates adapted to the given base line the six quadratic outputs
are a quotient of the seven products by a line. Three scalar values
suffice to detect any polynomial relation of degree two. -/
theorem sixQuaternary_baseLine_quotient_of_grid (S : Finset k) (size : 2<S.card) (M : NormalForms k 4 6)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : linearPoints U⊆M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6),
      Function.Surjective A ∧ finrank k A.ker=1 ∧
      (∀ z : Vec k 2,e (baseLineCoordinates k z)∈U) ∧ ∀ t,M.mapValue (e t)=A (baseLineQuadraticValue t) := by
  obtain ⟨e,A,onto,dim,frame,values⟩ := quaternary_baseLine_quotient_of_grid S size M U two base
  exact ⟨e,A,onto,by omega,frame,values⟩

/-- Quotient presentation over any infinite field, including the
algebraic closure of each residue field. -/
theorem sixQuaternary_baseLine_quotient [Infinite k] (M : NormalForms k 4 6)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : linearPoints U⊆M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6),
      Function.Surjective A ∧ finrank k A.ker=1 ∧
      (∀ z : Vec k 2,e (baseLineCoordinates k z)∈U) ∧ ∀ t,M.mapValue (e t)=A (baseLineQuadraticValue t) := by
  let S := (Finset.range 3).map (Infinite.natEmbedding k)
  exact sixQuaternary_baseLine_quotient_of_grid S (by simp [S]) M U two base

end DimensionGrowth
