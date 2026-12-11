/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointRemainder
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixFibreBounds

/-! Along each base ray the translated quadratic output is affine
linear. If the displacement output and the target are independent,
the active endpoint scalar and the location on that ray are unique. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n f : ℕ}

private def baseRaySlice (w d : Vec k n) (H N v : Vec k f) (j : Fin 2) : Set (Vec k (n+2)) :=
  {z | ∃ s : k,front (n:=2) z=s • w+d ∧ back (m:=n) z j • (H+s • N)= -v}

private theorem baseRaySlice_dimension [Infinite k] (w d : Vec k n) (H N v : Vec k f)
    (j : Fin 2) (nh : H≠0) (ind : v∉k ∙ H) : dimAtMost (baseRaySlice w d H N v j) 1 := by
  let u : Vec k (n+2) := Fin.append 0 (Pi.single j.rev 1)
  have nu : u≠0 := by
    intro z
    have h := congrFun z (j.rev.natAdd n)
    exact one_ne_zero (by simpa only [u,Fin.append_right,Pi.single_eq_same,Pi.zero_apply] using h)
  have cap : finrank k (k ∙ u)≤1 := (finrank_span_singleton nu).le
  apply determinantAffineDifference_dimension _ (k ∙ u) cap
  rintro x ⟨s,xt,xe⟩ y ⟨t,yt,ye⟩
  let r := back (m:=n) x j
  let b := back (m:=n) y j
  have nv : v≠0 := fun eq ↦ ind (eq ▸ (Submodule.zero_mem _))
  have nr : r≠0 := by
    rintro z
    change r • _= -v at xe
    rw [z,zero_smul,zero_eq_neg] at xe
    exact nv xe
  have li : LinearIndependent k ![N,H] := linearIndependent_fin2.mpr ⟨nh,fun a eq ↦ by
    apply ind
    refine Submodule.mem_span_singleton.mpr ⟨-(r*(1+s*a)),?_⟩
    change a • H=N at eq
    rw [←eq,smul_smul,show H+(s*a) • H=(1+s*a) • H by rw [add_smul,one_smul],smul_smul] at xe
    change (r*(1+s*a)) • H= -v at xe
    rw [neg_smul,xe,neg_neg]⟩
  have repr (a l : k) : Fintype.linearCombination k ![N,H] ![a*l,a]=a • (H+l • N) := by
    simp [Fintype.linearCombination_apply,Fin.sum_univ_two,smul_add,smul_smul,add_comm]
  have eq : (![r*s,r]:Vec k 2)=![b*t,b] := li.fintypeLinearCombination_injective
    ((repr r s).trans (xe.trans (ye.symm.trans (repr b t).symm)))
  have rb : r=b := congrFun eq 1
  have ss : s=t := mul_left_cancel₀ nr (show r*s=r*t from (congrFun eq 0).trans (congrArg (· * t) rb.symm))
  have fst : front (n:=2) x=front (n:=2) y := by rw [xt,yt,ss]
  refine Submodule.mem_span_singleton.mpr ⟨back (m:=n) x j.rev-back (m:=n) y j.rev,?_⟩
  funext i
  cases i using Fin.addCases with
  | left i =>
    change _*(Fin.append (0 : Vec k n) (Pi.single j.rev (1:k)) (i.castAdd 2))=front (n:=2) x i-front (n:=2) y i
    rw [Fin.append_left,fst,sub_self];simp
  | right i =>
    change _*(Fin.append (0 : Vec k n) (Pi.single j.rev (1:k)) (i.natAdd n))=back (m:=n) x i-back (m:=n) y i
    rw [Fin.append_right]
    change back (m:=n) x j=back (m:=n) y j at rb
    fin_cases j <;> fin_cases i <;> simp [Fin.rev] <;> exact (sub_eq_zero.mpr rb).symm

/-- Outside proportional frequencies the boundary of the nonzero
endpoint open in the full incidence costs at most one dimension. -/
theorem finiteBase_independentEndpointBoundary [Infinite k] [NeZero (2:k)] (M : NormalForms k n f)
    (finite : M.base.Finite) (p : Vec k n) (v : Vec k f) (nh : M.mapValue p≠0) (ind : v∉k ∙ M.mapValue p) :
    dimAtMost (fullEndpointFiber M p v \ twoEndpointFiber M p v) 1 := by
  obtain ⟨R,cover⟩ := normalForms_finiteBase_directions M finite
  let index := (Fintype.equivFin R).symm
  let w (j : Fin (Fintype.card R)) := (index j).val
  have root (j) : M.mapValue (w j)=0 := (cover _).mpr ⟨w j,(index j).property,Submodule.mem_span_singleton_self _⟩
  let H := M.mapValue p
  let N (q : Vec k n) (j : Fin (Fintype.card R)) := (jacobian M.outputs q).mulVecLin (w j)
  have shift (q : Vec k n) (s : k) (j) : M.mapValue (s • w j+q)=M.mapValue q+s • N q j := by
    funext i
    change eval (s • w j+q) (M.outputs i)=eval q (M.outputs i)+s*((jacobian M.outputs q).row i ⬝ᵥ w j)
    rw [quadric_normalIncrement (M.quadratic i),(M.quadratic i).eval_smul,show eval (w j) (M.outputs i)=0 from congrFun (root j) i,
      M.jacobian_quadric_row,dotProduct_smul]
    ring
  have negP : M.mapValue (-p)=H := by
    funext i
    change eval (-p) (M.outputs i)=eval p _
    rw [←neg_one_smul k p,(M.quadratic i).eval_smul];ring
  let parts (j : Fin (Fintype.card R)) := baseRaySlice (w j) 0 H (N p j) v 1 ∪ baseRaySlice (w j) (-p) H (N (-p) j) v 0
  have small (j) : dimAtMost (parts j) 1 := dimAtMost_union (baseRaySlice_dimension _ _ _ _ _ _ nh ind)
    (baseRaySlice_dimension _ _ _ _ _ _ nh ind)
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin parts small)
  rintro z ⟨hz,out⟩
  by_cases left : M.mapValue (front (n:=2) z)=0
  · obtain ⟨u,hu,mem⟩ := (cover _).mp left
    obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp mem
    let j := index.symm ⟨u,hu⟩
    have rep : front (n:=2) z=s • w j := by simpa [w,j] using eq.symm
    have val := hz.2
    rw [left,smul_zero,zero_add,rep,shift] at val
    exact Set.mem_iUnion.mpr ⟨j,Or.inl ⟨s,by simpa using rep,val⟩⟩
  have right : M.mapValue (front (n:=2) z+p)=0 := by
    by_contra ne
    exact out ⟨hz.1,left,ne,hz.2⟩
  obtain ⟨u,hu,mem⟩ := (cover _).mp right
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp mem
  let j := index.symm ⟨u,hu⟩
  have rep : front (n:=2) z=s • w j+-p := by
    have h : s • w j=front (n:=2) z+p := by simpa [w,j] using eq
    rw [h];abel
  have val := hz.2
  rw [right,smul_zero,add_zero,rep,shift,negP] at val
  exact Set.mem_iUnion.mpr ⟨j,Or.inr ⟨s,rep,val⟩⟩

end DimensionGrowth
