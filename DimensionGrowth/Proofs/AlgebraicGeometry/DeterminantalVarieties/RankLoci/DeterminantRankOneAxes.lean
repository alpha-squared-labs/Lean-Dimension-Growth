/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceSpan
import Mathlib.Data.Matrix.Basis

/-! Two complete rulings in a trace section determine the image of
each of its rank-one points. The normal of rank two has just such
a column and a row coming from its two kernels. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem determinantField_tensorColumn {u v a b : Vec k 3} (nv : v≠0)
    (eq : vecMulVec u v=vecMulVec a b) : ∃ c : k,u=c • a := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
  have nonzero : v j≠0 := hj
  refine ⟨b j / v j,funext fun i ↦ ?_⟩
  have e := congrFun (congrFun eq i) j
  change u i*v j=a i*b j at e
  change u i=b j/v j*a i
  field_simp
  exact e.trans (mul_comm ..)

theorem determinantField_tensorRow {u v a b : Vec k 3} (nu : u≠0)
    (eq : vecMulVec u v=vecMulVec a b) : ∃ c : k,v=c • b :=
  determinantField_tensorColumn nu (by simpa only [transpose_vecMulVec] using congrArg Matrix.transpose eq)

theorem determinantField_tensorNeZero {u v : Vec k 3} (nu : u≠0) (nv : v≠0) : vecMulVec u v≠0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
  exact fun eq ↦ mul_ne_zero hi hj (congrFun (congrFun eq i) j)

theorem determinantField_tensorCrossing {u v : Vec k 3} {X : Mat k 3}
    (nu : u≠0) (col : ∃ y, X=vecMulVec u y) (row : ∃ x,X=vecMulVec x v) :
    ∃ c : k, X=c • vecMulVec u v := by
  obtain ⟨y,ey⟩ := col
  obtain ⟨x,ex⟩ := row
  obtain ⟨c,cy⟩ := determinantField_tensorRow nu (ey.symm.trans ex)
  exact ⟨c,ey.trans (by rw [cy,vecMulVec_smul])⟩

/-- Once the actions on a complete column and a complete row have
been normalized, the two pencils joining an arbitrary rank-one point
to those rulings determine it projectively. -/
theorem determinantField_axisReconstruction (N : Mat k 3) (T : Mat k 3 →ₗ[k] Mat k 3)
    (F G : Vec k 3 →ₗ[k] Vec k 3) (fi : Function.Injective F) (gi : Function.Injective G)
    (e d : Vec k 3) (ne : e≠0) (nd : d≠0)
    (rows : ∀ u,(N*vecMulVec u d).trace=0) (cols : ∀ v,(N*vecMulVec e v).trace=0)
    (left : ∀ u,T (vecMulVec u d)=vecMulVec (F u) (G d))
    (right : ∀ v,T (vecMulVec e v)=vecMulVec (F e) (G v))
    (faithful : ∀ M : Mat k 3,(N*M).trace=0 → T M=0 → M=0)
    (low : ∀ M : Mat k 3,(N*M).trace=0 → M.rank≤1 → (T M).rank≤1)
    (u v : Vec k 3) (inside : (N*vecMulVec u v).trace=0) :
    ∃ c : k,T (vecMulVec u v)=c • vecMulVec (F u) (G v) := by
  by_cases uc : ∃ a : k,u=a • e
  · obtain ⟨c,rfl⟩ := uc
    exact ⟨1,by rw [smul_vecMulVec,map_smul,right,map_smul,smul_vecMulVec,one_smul]⟩
  by_cases vd : ∃ a : k,v=a • d
  · obtain ⟨c,rfl⟩ := vd
    exact ⟨1,by rw [vecMulVec_smul,map_smul,left,map_smul,vecMulVec_smul,one_smul]⟩
  have nu : u≠0 := fun z ↦ uc ⟨0,z.trans (zero_smul _ _).symm⟩
  have nv : v≠0 := fun z ↦ vd ⟨0,z.trans (zero_smul _ _).symm⟩
  let X := T (vecMulVec u v)
  have xne : X≠0 := fun vanish ↦ determinantField_tensorNeZero nu nv (faithful _ inside vanish)
  have xlow : X.rank≤1 := low _ inside (rank_vecMulVec_le ..)
  have f0 := (map_ne_zero_iff F fi).mpr ne
  have g0 := (map_ne_zero_iff G gi).mpr nd
  have fu := (map_ne_zero_iff F fi).mpr nu
  have gv := (map_ne_zero_iff G gi).mpr nv
  have pair₁ : (X+vecMulVec (F u) (G d)).rank≤1 := by
    rw [←left,show X=T (vecMulVec u v) from rfl,←map_add,←vecMulVec_add]
    exact low _ (by rw [vecMulVec_add,mul_add,trace_add,inside,rows,add_zero]) (rank_vecMulVec_le ..)
  have pair₂ : (X+vecMulVec (F e) (G v)).rank≤1 := by
    rw [←right,show X=T (vecMulVec u v) from rfl,←map_add,←add_vecMulVec]
    exact low _ (by rw [add_vecMulVec,mul_add,trace_add,inside,cols,add_zero]) (rank_vecMulVec_le ..)
  rcases determinantRankOne_pencil X (F u) (G d) fu g0 xlow pair₁ with col|row
  · rcases determinantRankOne_pencil X (F e) (G v) f0 gv xlow pair₂ with same|wanted
    · obtain ⟨y,ey⟩ := col
      obtain ⟨z,ez⟩ := same
      have ny : y≠0 := by rintro rfl; exact xne (ey.trans (vecMulVec_zero _))
      obtain ⟨a,eq⟩ := determinantField_tensorColumn ny (ey.symm.trans ez)
      exact (uc ⟨a,fi (eq.trans (F.map_smul ..).symm)⟩).elim
    · exact determinantField_tensorCrossing fu col wanted
  · rcases determinantRankOne_pencil X (F e) (G v) f0 gv xlow pair₂ with other|same
    · obtain ⟨c,wrong⟩ := determinantField_tensorCrossing f0 other row
      have killed : T (vecMulVec u v-c • vecMulVec e d)=0 := by
        rw [map_sub,map_smul,left,←wrong,sub_self]
      have source := sub_eq_zero.mp (faithful _ (by rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,inside,cols,smul_zero,sub_zero]) killed)
      rw [←smul_vecMulVec] at source
      obtain ⟨a,eq⟩ := determinantField_tensorColumn nv source
      exact (uc ⟨a*c,eq.trans (smul_smul ..)⟩).elim
    · obtain ⟨y,ey⟩ := same
      obtain ⟨z,ez⟩ := row
      have ny : y≠0 := by rintro rfl; exact xne (ey.trans (zero_vecMulVec _))
      obtain ⟨a,eq⟩ := determinantField_tensorRow ny (ey.symm.trans ez)
      exact (vd ⟨a,gi (eq.trans (G.map_smul ..).symm)⟩).elim

end DimensionGrowth
