/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSegreDeterminant
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The rank-one trace normal in the eight-variable endpoint estimates. All changes of coordinates
are over the field that defines the matrix presentation and preserve
the equation, including its scalar and all extra vertex coordinates. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

private theorem completeThirdColumn {k : Type} [Field k] (v : Vec k 3) (nz : v≠0) :
    ∃ A : Mat k 3, IsUnit A ∧ A.col 2=v := by
  obtain ⟨j,active⟩ := Function.ne_iff.mp nz
  change v j≠0 at active
  fin_cases j
  · refine ⟨!![0,0,v 0; 1,0,v 1; 0,1,v 2],?_,by ext i; fin_cases i <;> rfl⟩
    simpa [isUnit_iff_isUnit_det,det_fin_three] using active
  · refine ⟨!![1,0,v 0; 0,0,v 1; 0,1,v 2],?_,by ext i; fin_cases i <;> rfl⟩
    simpa [isUnit_iff_isUnit_det,det_fin_three] using active
  · refine ⟨!![1,0,v 0; 0,1,v 1; 0,0,v 2],?_,by ext i; fin_cases i <;> rfl⟩
    simpa [isUnit_iff_isUnit_det,det_fin_three] using active

private def readTrilinearBlock {k : Type} [Field k] (c : k) : Mat k 3 →ₗ[k] (Vec k 4 × Vec k 4) where
  toFun M := (c • ![-M 1 1,M 1 0,M 0 1,-M 0 0],![M 0 2,M 1 2,M 2 0,M 2 1])
  map_add' M N := by ext i <;> fin_cases i <;> simp [mul_add,add_comm]
  map_smul' a M := by ext i <;> fin_cases i <;> simp [mul_left_comm]

/-- A determinant restricted to a trace hyperplane of normal rank one
is the pure trilinear tensor on two binary factors and four independent
coefficient coordinates. No algebraic closure or extraction of roots is required. -/
theorem determinantSection_rankOne_trilinear {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (sectionModel : determinantSection F 1) :
    presents F (fun z : Vec k 4 × Vec k 4 ↦ dot z.1 (segreFourValues z.2)) := by
  classical
  obtain ⟨N,L,rank,image,values⟩ := sectionModel
  obtain ⟨i,u,v,unit,eq⟩ := determinantRankOne_normalized N rank.le
  have nu : u≠0 := fun h ↦ one_ne_zero ((unit.symm.trans (congrFun h i)))
  have nv : v≠0 := by rintro rfl; rw [eq,vecMulVec_zero,rank_zero] at rank; contradiction
  obtain ⟨P,up,colP⟩ := completeThirdColumn v nv
  obtain ⟨Q,uq,colQ⟩ := completeThirdColumn u nu
  let U := Pᵀ
  have uu : IsUnit U := (isUnit_transpose P).mpr up
  let T := (LinearMap.mulRight k Q).comp ((LinearMap.mulLeft k U).comp L)
  have transform (x) : T x=U*(L x)*Q := rfl
  have trace (M : Mat k 3) : (U*M*Q) 2 2=(N*M).trace := by
    rw [eq,vecMulVec_mul,trace_vecMulVec,dotProduct_comm]
    change (Pᵀ*M*Q) 2 2=(v ᵥ* M) ⬝ᵥ u
    rw [←colP,←colQ]
    rfl
  have rootTrace (x) : (N*L x).trace=0 := by
    change L x ∈ {M | (N*M).trace=0}
    rw [←image]
    exact Set.mem_range_self x
  let t := U.det*Q.det
  have ut : t≠0 := mul_ne_zero ((isUnit_iff_isUnit_det U).mp uu).ne_zero ((isUnit_iff_isUnit_det Q).mp uq).ne_zero
  let c := t⁻¹
  have useDet (x) : eval x F=c*(T x).det := by
    rw [values,transform,det_mul,det_mul]
    change _=(U.det*Q.det)⁻¹*(U.det*(L x).det*Q.det)
    apply (eq_inv_mul_iff_mul_eq₀ ut).mpr
    ring
  refine ⟨(readTrilinearBlock c).comp T,?_,?_⟩
  · rintro ⟨a,z⟩
    let M : Mat k 3 := !![-(t*a 3),t*a 2,z 0; t*a 1,-(t*a 0),z 1; z 2,z 3,0]
    let G := U⁻¹*M*Q⁻¹
    have back : U*G*Q=M := by
      dsimp only [G]; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv U ((isUnit_iff_isUnit_det U).mp uu),one_mul,
        Matrix.mul_assoc,Matrix.nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp uq),mul_one]
    have zero : (N*G).trace=0 := (trace G).symm.trans (by rw [back]; rfl)
    obtain ⟨x,hx⟩ : G∈Set.range L := image.symm ▸ zero
    refine ⟨x,?_⟩
    change readTrilinearBlock c (T x)=(a,z)
    rw [transform,hx,back]
    ext j <;> fin_cases j <;> simp [readTrilinearBlock,M,c,ut]
  · intro x
    have zero : (T x) 2 2=0 := (trace (L x)).trans (rootTrace x)
    rw [useDet]
    change c*(T x).det=dot (readTrilinearBlock c (T x)).1 (segreFourValues (readTrilinearBlock c (T x)).2)
    simp [det_fin_three,zero,readTrilinearBlock,segreFourValues,dot,Fin.sum_univ_four]
    ring

end DimensionGrowth
