/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Statements.Local

/-! Differential rank strata for a finite homogeneous quadratic map.
The incidence `dH(p)u = 0` projects with finite fibres by `(p,u) ↦ p+u`.
Polarization gives this fact even in odd positive characteristic. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {t f : ℕ}

private theorem jacobian_quadric_row (M : NormalForms k t f) (p : Vec k t) (i : Fin f) :
    (jacobian M.outputs p).row i = quadricHessian k t (M.outputs i) *ᵥ p := by
  funext j
  change eval p (pderiv j (M.outputs i))=_
  rw [(quadricHessian_spec (M.quadratic i)).2.1 j]
  simp [linForm,Matrix.mulVec,dotProduct]

/-- Evaluation at the opposite ends of a chord recovers the differential
of the quadratic map at its midpoint. -/
theorem quadraticValue_chord [NeZero (2:k)] (M : NormalForms k t f) (p u : Vec k t) :
    M.mapValue (p+u) - M.mapValue (p-u) = (2:k) • (jacobian M.outputs p *ᵥ u) := by
  funext i
  let A := quadricHessian k t (M.outputs i)
  obtain ⟨sym,_,values⟩ := quadricHessian_spec (M.quadratic i)
  have diag (z : Vec k t) : z ⬝ᵥ A *ᵥ z=2*eval z (M.outputs i) := values z
  have plus := diag (p+u)
  have minus := diag (p-u)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    sym.dotProduct_mulVec_comm (x:=u) (y:=p)] at plus
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    sym.dotProduct_mulVec_comm (x:=u) (y:=p)] at minus
  change eval (p+u) (M.outputs i) - eval (p-u) (M.outputs i) =
    2 * ((jacobian M.outputs p).row i ⬝ᵥ u)
  rw [M.jacobian_quadric_row p i,dotProduct_comm _ u,sym.dotProduct_mulVec_comm (x:=u) (y:=p)]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination minus - plus

private def quadricKernelPairs (M : NormalForms k t f) : Set (Vec k (t+t)) :=
  {z | jacobian M.outputs (front (n:=t) z) *ᵥ back (m:=t) z=0}

private theorem quadricKernelPairs_complexity (M : NormalForms k t f) :
    ∃ b, complexity M.quadricKernelPairs b := by
  let E (i : Fin f) : Poly k (t+t) := ∑ j,
    rename (Fin.castAdd t) (pderiv j (M.outputs i)) * X (j.natAdd t)
  let U : Chart k (t+t) := ⟨List.ofFn E,[]⟩
  have val (z : Vec k (t+t)) (i : Fin f) :
      eval z (E i) = (jacobian M.outputs (front (n:=t) z) *ᵥ back (m:=t) z) i := by
    simp only [E,map_sum,map_mul,eval_rename,eval_X,jacobian,of_apply,mulVec,dotProduct]
    rfl
  have eq : M.quadricKernelPairs=U.carrier := by
    ext z
    simp [quadricKernelPairs,U,Chart.carrier,funext_iff,val]
  obtain ⟨b,hb⟩ := U.exists_bound
  exact ⟨_,eq ▸ Chart.complexity_carrier hb⟩

variable [IsAlgClosed k] [NeZero (2:k)]

private theorem quadricKernelPairs_dimension (M : NormalForms k t f) (free : M.base=∅) :
    affineDim M.quadricKernelPairs ≤ (t : WithBot ℕ∞) := by
  let E (i : Fin t) : Poly k (t+t) := X (i.castAdd t)+X (i.natAdd t)
  let D (z : Vec k (t+t)) := front (n:=t) z - back (m:=t) z
  have sum (z : Vec k (t+t)) : (fun i ↦ eval z (E i))=front (n:=t) z+back (m:=t) z :=
    funext fun i ↦ by simp [E,front,back]
  have fibre (v : Vec k t) : dimAtMost {z | z ∈ M.quadricKernelPairs ∧ ∀ i, eval z (E i)=v i} 0 := by
    let S := {z | z ∈ M.quadricKernelPairs ∧ ∀ i, eval z (E i)=v i}
    have fixed {z} (hz : z∈S) : front (n:=t) z + back (m:=t) z=v := (sum z).symm.trans (funext hz.2)
    have subset : D '' S ⊆ M.fiber (M.mapValue v) := by
      rintro _ ⟨z,hz,rfl⟩
      have chord := M.quadraticValue_chord (front (n:=t) z) (back (m:=t) z)
      rw [fixed hz,show jacobian M.outputs _ *ᵥ _=0 from hz.1,smul_zero,sub_eq_zero] at chord
      exact chord.symm
    apply dimAtMost_zero_of_finite
    apply Set.Finite.of_finite_image ((M.baseFree_fibre_finite free _).subset subset)
    intro z hz w hw ew
    have s := (fixed hz).trans (fixed hw).symm
    have left (j : Fin t) : z (j.castAdd t)=w (j.castAdd t) := by
      have plus := congrFun s j
      have minus := congrFun ew j
      change z (j.castAdd t)+z (j.natAdd t)=w (j.castAdd t)+w (j.natAdd t) at plus
      change z (j.castAdd t)-z (j.natAdd t)=w (j.castAdd t)-w (j.natAdd t) at minus
      apply mul_left_cancel₀ (NeZero.ne (2:k))
      linear_combination plus+minus
    funext i
    cases i using Fin.addCases with
    | left j => exact left j
    | right j =>
      have plus := congrFun s j
      change z (j.castAdd t)+z (j.natAdd t)=w (j.castAdd t)+w (j.natAdd t) at plus
      rw [left j] at plus
      exact add_left_cancel plus
  have dim := constructible_fibre_dimension M.quadricKernelPairs M.quadricKernelPairs_complexity E fibre
  rw [Nat.cast_zero,add_zero] at dim
  exact dim.trans ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ t))

omit [NeZero (2:k)] in
/-- The incidence of kernel directions controls the Jacobian rank locus
through the exact dimension of the linear kernel over each point. -/
theorem jacobianRank_dimension_of_kernelPairs (M : NormalForms k t f)
    (cap : affineDim {z : Vec k (t+t) | jacobian M.outputs (front (n:=t) z) *ᵥ back (m:=t) z=0}≤t) (g : ℕ) :
    dimAtMost {p : Vec k t | (jacobian M.outputs p).rank ≤ g} g := by
  by_cases high : t≤g
  · apply dimAtMost_of_affineDim_le
    apply ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ t)).trans
    exact_mod_cast high
  let s := t-g-1
  have split : g+(s+1)=t := by dsimp [s]; omega
  obtain ⟨b,hb⟩ := M.quadricKernelPairs_complexity
  obtain ⟨_,bound⟩ := largeFibreCover t t b g s
  obtain ⟨_,_,dim,inc⟩ := bound k M.quadricKernelPairs hb
    (split.symm ▸ dimAtMost_of_affineDim_le _ (cap))
  apply dimAtMost_subset _ dim
  intro p hp
  apply inc
  intro low
  let A := (jacobian M.outputs p).mulVecLin
  have eq : {u : Vec k t | Fin.append p u ∈ M.quadricKernelPairs} = (A.ker : Set (Vec k t)) := by
    ext u
    change (jacobian M.outputs (front (n:=t) (Fin.append p u)) *ᵥ back (m:=t) (Fin.append p u)=0) ↔
      jacobian M.outputs p *ᵥ u=0
    rw [show front (n:=t) (Fin.append p u)=p from funext (Fin.append_left p u),
      show back (m:=t) (Fin.append p u)=u from funext (Fin.append_right p u)]
  have cap := affineDim_le_of_dimAtMost low
  rw [eq,subspace_affineDim] at cap
  have cap' : finrank k A.ker≤s := by exact_mod_cast cap
  have dims := A.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,show finrank k A.range=(jacobian M.outputs p).rank from finrank_range_mulVecLin _] at dims
  change (jacobian M.outputs p).rank ≤ g at hp
  omega

/-- For a system of homogeneous quadrics without a common projective zero,
the dimension of the locus of differential rank at most `g` is at most `g`.
This holds directly over every algebraically closed field of characteristic
different from two. -/
theorem baseFree_jacobianRank_dimension (M : NormalForms k t f) (free : M.base=∅) (g : ℕ) :
    dimAtMost {p : Vec k t | (jacobian M.outputs p).rank ≤ g} g :=
  M.jacobianRank_dimension_of_kernelPairs (M.quadricKernelPairs_dimension free) g

end DimensionGrowth.NormalForms
