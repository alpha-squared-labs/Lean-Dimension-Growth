/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveResidualModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence

/-! A four-dimensional normal-pair locus off the common radical and a
one-dimensional locus on it give dimension thirteen for the entire
Hessian kernel incidence of each active ten-variable model. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]

private def signedPairMap (s : k) : Vec k 5 →ₗ[k] Vec k 8 :=
  let X (i : Fin 3) : Vec k 5 →ₗ[k] k := LinearMap.proj i.succ.succ
  let A : Vec k 5 →ₗ[k] Vec k 4 := LinearMap.pi (Fin.cons (LinearMap.proj 0) X)
  let B : Vec k 5 →ₗ[k] Vec k 4 := LinearMap.pi (Fin.cons (LinearMap.proj 1) (fun i ↦ s • X i))
  (splitEndpointCoordinates k 4 4).symm.toLinearMap.comp (A.prod B)

omit [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] in
private theorem signedPairMap_apply (s z w : k) (u : Vec k 3) :
    signedPairMap s (Fin.cons z (Fin.cons w u))=Fin.append (Fin.cons z u) (Fin.cons w (s • u)) := by
  apply congrArg₂ (fun (x y : Vec k 4) ↦ Fin.append x y)
  · funext i
    cases i using Fin.cases <;> simp [LinearMap.pi_apply]
  · funext i
    cases i using Fin.cases <;> simp [LinearMap.pi_apply]

private def signedPairLocus (c : k) (l : Vec k 3) (s : k) : Set (Vec k 8) :=
  let f := dotProductEquiv k (Fin 5) (Fin.cons 1 (Fin.cons (-s) 0))
  let g := dotProductEquiv k (Fin 5) (Fin.cons (3*c) (Fin.cons (3*c*s) ((2:k) • l)))
  (f.ker.map (signedPairMap s) : Set _) ∪ (g.ker.map (signedPairMap s) : Set _)

private theorem signedPairLocus_dim (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0) (s : k) :
    dimAtMost (signedPairLocus c l s) 4 := by
  have price (w : Vec k 5) (nz : w≠0) :
      dimAtMost (((dotProductEquiv k (Fin 5) w).ker.map (signedPairMap s)) : Set (Vec k 8)) 4 := by
    let f := dotProductEquiv k (Fin 5) w
    have dim := f.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
    rw [finrank_fin_fun] at dim
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim]
    exact_mod_cast (Submodule.finrank_map_le (signedPairMap s) f.ker).trans (show finrank k f.ker≤4 by omega)
  apply dimAtMost_union (price _ ?_) (price _ ?_)
  · intro eq
    exact one_ne_zero (congrFun eq 0)
  · intro eq
    rcases active with nc | nl
    · exact mul_ne_zero (NeZero.ne (3:k)) nc (congrFun eq 0)
    · apply nl
      funext i
      have entry := congrFun eq i.succ.succ
      exact (mul_eq_zero.mp (show (2:k)*l i=0 by simpa only [Fin.cons_succ,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using entry)).resolve_left (NeZero.ne (2:k))

omit [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] in
private theorem signedPairLocus_mem (c : k) (l : Vec k 3) (s : k) (x y : Vec k 4)
    (tail : Fin.tail y=s • Fin.tail x)
    (eq : (x 0-s*y 0)*(3*c*(x 0+s*y 0)+2*dot l (Fin.tail x))=0) :
    Fin.append x y∈signedPairLocus c l s := by
  let w : Vec k 5 := Fin.cons (x 0) (Fin.cons (y 0) (Fin.tail x))
  have consDot {n : ℕ} (a b : k) (u v : Vec k n) : Fin.cons a u ⬝ᵥ Fin.cons b v=a*b+u ⬝ᵥ v := by
    simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  have maps : signedPairMap s w=Fin.append x y := by
    rw [show w=_ from rfl,signedPairMap_apply,←tail,Fin.cons_self_tail,Fin.cons_self_tail]
  rcases mul_eq_zero.mp eq with left | right
  · refine Or.inl ⟨w,?_,maps⟩
    change (Fin.cons 1 (Fin.cons (-s) (0:Vec k 3))) ⬝ᵥ w=0
    simpa only [w,consDot,zero_dotProduct,add_zero,one_mul,neg_mul,sub_eq_add_neg] using left
  · refine Or.inr ⟨w,?_,maps⟩
    change Fin.cons (3*c) (Fin.cons (3*c*s) ((2:k) • l)) ⬝ᵥ w=0
    simp only [w,consDot,smul_dotProduct,smul_eq_mul]
    change 3*c*x 0+(3*c*s*y 0+2*dot l (Fin.tail x))=0
    linear_combination right

private def axisPairDirection (s : k) : Vec k 8 :=
  Fin.append (Fin.cons 1 (0:Vec k 3)) (Fin.cons s (0:Vec k 3))

omit [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] in
private theorem axisPair_mem {s : k} {x y : Vec k 4} (xzero : Fin.tail x=0) (yzero : Fin.tail y=0)
    (eq : y 0=s*x 0) : Fin.append x y∈k ∙ axisPairDirection s := by
  apply Submodule.mem_span_singleton.mpr ⟨x 0,?_⟩
  funext i
  change x 0*(Fin.append (Fin.cons 1 (0:Vec k 3)) (Fin.cons s (0:Vec k 3)) i)=Fin.append x y i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left,Fin.append_left]
    cases i using Fin.cases with
    | zero => exact mul_one _
    | succ j => exact (mul_zero _).trans (congrFun xzero j).symm
  | right i =>
    rw [Fin.append_right,Fin.append_right]
    cases i using Fin.cases with
    | zero => exact (mul_comm _ _).trans eq.symm
    | succ j => exact (mul_zero _).trans (congrFun yzero j).symm

/-- Both residual types use the same complete rank filtration. The
normal-pair loci are images of linear subspaces over the given field. -/
theorem activeSquare_gradientPairs_dimension (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0) :
    dimAtMost (activeSquareNormal c l).gradientPairs 13 := by
  let M := activeSquareNormal c l
  let big := signedPairLocus c l 1 ∪ signedPairLocus c l (-1)
  let tiny := ((k ∙ axisPairDirection (1:k)) : Set (Vec k 8)) ∪ ((k ∙ axisPairDirection (-1:k)) : Set (Vec k 8))
  have db : dimAtMost big 4 := dimAtMost_union (signedPairLocus_dim c l active 1) (signedPairLocus_dim c l active (-1))
  have axisDim (s : k) : dimAtMost ((k ∙ axisPairDirection s) : Set (Vec k 8)) 1 := by
    have nz : axisPairDirection s≠0 := fun eq ↦ one_ne_zero (by
      simpa only [axisPairDirection,Fin.append_left,Fin.cons_zero,Pi.zero_apply] using congrFun eq ((0:Fin 4).castAdd 4))
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim,finrank_span_singleton nz]
  have dt : dimAtMost tiny 1 := dimAtMost_union (axisDim 1) (axisDim (-1))
  apply M.gradientPairs_dimension_of_normalLoci 1 (fun g ↦ if g<3 then tiny else big)
  · intro v hv
    let ab : Vec k (6+6) := front v
    let xy : Vec k (4+4) := back v
    let x : Vec k 4 := front xy
    let y : Vec k 4 := back xy
    let a : Vec k 6 := front ab
    let b : Vec k 6 := back ab
    have orig : Fin.append x y=xy := Fin.append_castAdd_natAdd
    have out : M.mapValue x=M.mapValue y := hv.1
    have grad : (jacobian M.outputs x)ᵀ *ᵥ a+gradientAt M.residual x=
        (jacobian M.outputs y)ᵀ *ᵥ b+gradientAt M.residual y := hv.2
    change xy∈(if (jacobian M.outputs x).rank<3 then tiny else big)
    split_ifs with low
    · have xzero : Fin.tail x=0 := by
        by_contra nx
        exact low.not_ge ((activeSquare_jacobian c l x).2.2 nx).ge
      obtain ⟨yz,eq⟩ := activeSquare_axisPair c l active x y a b xzero out grad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with plus | minus
      · exact orig ▸ Or.inl (axisPair_mem xzero yz (by simpa only [one_mul] using plus : y 0=(1:k)*x 0))
      · exact orig ▸ Or.inr (axisPair_mem xzero yz (by simpa only [neg_one_mul] using minus : y 0=(-1:k)*x 0))
    · obtain ⟨s,h,tail,eq⟩ := activeSquare_signedPair c l x y a b out grad
      have mem := orig ▸ signedPairLocus_mem c l s x y tail eq
      rcases h with rfl | rfl
      · exact Or.inl mem
      · exact Or.inr mem
  · intro g
    split_ifs with low
    · exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost dt).trans (by exact_mod_cast (show 1≤g+1 by omega)))
    · exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost db).trans (by exact_mod_cast (show 4≤g+1 by omega)))

end DimensionGrowth
