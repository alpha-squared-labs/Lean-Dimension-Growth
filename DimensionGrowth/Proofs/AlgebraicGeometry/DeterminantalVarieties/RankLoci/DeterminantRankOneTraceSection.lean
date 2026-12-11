/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionPresentations
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.Data.Matrix.Basis

/-! The rank-one trace section of a ternary matrix space. A normalized
column gives two parameters, the row factor three, and the trace
equation is nonzero on each of the three charts. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Each projective column chart writes a matrix as a pure tensor
with one normalized column-factor coordinate. This includes zero. -/
theorem determinantRankOne_normalized (M : Mat k 3) (rank : M.rank≤1) :
    ∃ (j : Fin 3) (u v : Vec k 3), u j=1 ∧ M=vecMulVec u v := by
  classical
  let W := Submodule.span k (Set.range M.col)
  have dim : finrank k W≤1 := M.finrank_span_range_col ▸ rank
  obtain ⟨z,all⟩ := finrank_le_one_iff.mp dim
  choose c hc using fun b ↦ all (⟨M.col b,Submodule.subset_span (Set.mem_range_self b)⟩ : W)
  have factor (a b : Fin 3) : M a b=c b*z.val a := (congrFun (congrArg Subtype.val (hc b).symm) a)
  by_cases zero : z.val=0
  · refine ⟨0,Pi.single 0 1,0,by simp,?_⟩
    ext a b
    simp [factor,zero,vecMulVec]
  obtain ⟨j,nz⟩ := Function.ne_iff.mp zero
  change z.val j≠0 at nz
  refine ⟨j,(z.val j)⁻¹ • z.val,fun b ↦ c b*z.val j,inv_mul_cancel₀ nz,?_⟩
  ext a b
  rw [factor]
  change c b*z.val a=((z.val j)⁻¹*z.val a)*(c b*z.val j)
  field_simp

/-- The bound holds on the original coordinates of any linear image
of the entire rank-at-most-one trace section. -/
theorem determinantRankOne_traceImage_dimension [Infinite k] {m : ℕ} (N : Mat k 3) (nz : N≠0)
    (R : Mat k 3 →ₗ[k] Vec k m) :
    dimAtMost (R '' {M : Mat k 3 | M.rank≤1 ∧ (N*M).trace=0}) 4 := by
  classical
  let u (j : Fin 3) : Fin 3 → Poly k 5 := j.insertNth 1 (fun a : Fin 2 ↦ X (a.castAdd 3))
  let v (b : Fin 3) : Poly k 5 := X (b.natAdd 2)
  let B (j : Fin 3) := vecMulVec (u j) v
  let P (j : Fin 3) := ((N.map C)*(B j)).trace
  let G (j : Fin 3) (i : Fin m) : Poly k 5 := ∑ a, ∑ b,
    C (R (Matrix.single a b 1) i)*(B j a b)
  have coordinates (j : Fin 3) (x y : Vec k 3) (normalized : x j=1) :
      (B j).map (eval (Fin.append (x ∘ j.succAbove) y))=vecMulVec x y := by
    ext a b
    refine Fin.succAboveCases j ?_ (fun s ↦ ?_) a <;>
      simp [B,u,v,vecMulVec,Fin.append_left,Fin.append_right,normalized]
  have trace (j : Fin 3) (x y : Vec k 3) (hx : x j=1) :
      eval (Fin.append (x ∘ j.succAbove) y) (P j)=(N*vecMulVec x y).trace := by
    let ev := eval (Fin.append (x ∘ j.succAbove) y)
    have co : (N.map C).map ev=N := by ext; simp [ev]
    have prod : ((N.map C)*(B j)).map ev=(N.map C).map ev*(B j).map ev := by
      ext a b; exact ev.map_matrix_mul _ _ a b
    change ev ((N.map C)*(B j)).trace=_
    rw [AddMonoidHom.map_trace,prod,co,coordinates j x y hx]
  have genuine (j : Fin 3) : P j≠0 := by
    intro empty
    have kill (x : Vec k 3) (hx : x j=1) : N *ᵥ x=0 := by
      funext b
      have spec := trace j x (Pi.single b 1) hx
      rw [empty,map_zero,mul_vecMulVec,trace_vecMulVec,dotProduct_single,mul_one] at spec
      exact spec.symm
    let e (a : Fin 3) : Vec k 3 := Pi.single a 1
    have killed : N *ᵥ e j=0 := kill (e j) (by simp [e])
    apply nz
    ext a b
    have h : N *ᵥ e b=0 := by
      by_cases eq : b=j
      · exact eq ▸ killed
      · have both := kill (e j+e b) (by simp [e,Pi.single_eq_of_ne (Ne.symm eq)])
        rwa [mulVec_add,killed,zero_add] at both
    simpa [e,mulVec_single_one] using congrFun h a
  let pieces (j : Fin 3) := parametrizedImage (a:=0) {x | eval x (P j)=0} (G j)
  have part (j : Fin 3) : dimAtMost (pieces j) 4 := by
    apply dimAtMost_of_affineDim_le
    have image := parametrizedImage_dimension (a:=0) {x | eval x (P j)=0} (G j)
    simpa only [Nat.cast_zero,add_zero] using image.trans
      (add_le_add_left (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (genuine j))) 0)
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin pieces part)
  rintro _ ⟨M,⟨rk,hyper⟩,rfl⟩
  obtain ⟨j,x,y,hx,rep⟩ := determinantRankOne_normalized M rk
  let z := Fin.append (x ∘ j.succAbove) y
  have coords : (B j).map (eval z)=M := (coordinates j x y hx).trans rep.symm
  refine Set.mem_iUnion.mpr ⟨j,z,(trace j x y hx).trans (rep ▸ hyper),0,?_⟩
  have empty : Fin.append z (0 : Vec k 0)=z := funext (fun i ↦ Fin.append_left z 0 i)
  rw [empty]
  have entries : ∑ a, ∑ b, M a b • (Matrix.single a b (1:k))=M := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using (Matrix.matrix_eq_sum_single M).symm
  have outputs : (∑ a, ∑ b, M a b • R (Matrix.single a b 1))=R M := by
    simpa only [map_sum,map_smul] using congrArg R entries
  funext i
  have entry (a b : Fin 3) : eval z (B j a b)=M a b := congrFun (congrFun coords a) b
  simp only [G,map_sum,map_mul,eval_C,entry]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun outputs i

end DimensionGrowth
