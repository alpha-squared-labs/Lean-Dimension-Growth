/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedDifferential
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedDifferential
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The rank-one normal differentials of the count for a maximal linear singular component. In the
marked plane their source lies in the radical of the ternary conic or in the projection of the
single omitted coefficient direction. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

private def axis : Vec k 5 := Fin.cons 1 (0 : Vec k 4)

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem liveAxis (M : NormalForms k 4 4) (noPlane : ¬containsPlane M.base)
    (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (inj : Function.Injective J)
    (e : Vec k 4 ≃ₗ[k] Vec k 4) (N : Matrix (Fin 4) (Fin 5) k)
    (mark : ∀ z,e (Fin.cons 0 z)=J z) (outputs : ∀ v,M.mapValue (e v)=N*ᵥplaneConicFiveValues A v) :
    N.mulVecLin axis≠0 := by
  intro dead
  apply noPlane
  refine ⟨J.range,(LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..),?_⟩
  rintro v ⟨u,hu⟩
  change M.mapValue v.rep=0
  rw [←hu,←mark,outputs]
  let v : Vec k 4 := Fin.cons 0 u
  have y : planeConicFiveValues A (Fin.cons 0 u)=quad A u • axis := by
    funext i
    cases i using Fin.cases with
    | zero => change quad A (Fin.tail v)=quad A u*1;rw [show Fin.tail v=u from Fin.tail_cons ..,mul_one]
    | succ j => change 0*v j=quad A u*0;rw [zero_mul,mul_zero]
  rw [y,mulVec_smul,show N*ᵥaxis=0 from dead,smul_zero]

omit [IsAlgClosed k] in
private theorem projectedKernel (M : NormalForms k 4 4) (A : Mat k 3) (sym : A.IsSymm)
    (e : Vec k 4 ≃ₗ[k] Vec k 4) (N : Matrix (Fin 4) (Fin 5) k) (live : N.mulVecLin axis≠0)
    (outputs : ∀ v,M.mapValue (e v)=N*ᵥplaneConicFiveValues A v) (z : Vec k 3)
    (radical : A*ᵥz≠0) (low : (jacobian M.outputs (e (Fin.cons 0 z))).rank≤1) :
    Fin.cons 0 z ∈ N.mulVecLin.ker.map (LinearMap.funLeft k k (@Fin.succ 4)) := by
  let p : Vec k 4 := Fin.cons 0 z
  let w := e p
  let D := (jacobian M.outputs w).mulVecLin
  have value (u : Vec k 4) : N.mulVecLin (differential A (Fin.cons 0 z) u)=D (e u) := by
    have eq := DFunLike.congr_fun (projectedDifferential M e N A sym outputs p) u
    exact eq.symm
  have member (u : Vec k 4) : N.mulVecLin (differential A (Fin.cons 0 z) u)∈D.range :=
    ⟨e u,(value u).symm⟩
  obtain ⟨i,active⟩ := Function.ne_iff.mp radical
  let c := 2*(A*ᵥz) i
  have cn : c≠0 := mul_ne_zero (NeZero.ne _) active
  let s : Vec k 4 := Fin.cons 0 (Pi.single i 1)
  have ds : differential A (Fin.cons 0 z) s=c • axis := by
    funext j
    cases j using Fin.cases with
    | zero =>
      change ((2:k) • (A*ᵥFin.tail p)) ⬝ᵥ Fin.tail s=c*1
      rw [show Fin.tail p=z from Fin.tail_cons ..,show Fin.tail s=Pi.single i 1 from Fin.tail_cons ..,dotProduct_single_one,mul_one]
      rfl
    | succ j =>
      change p 0*s j+p j*s 0=c*(0 : Vec k 4) j
      simp only [p,s,Fin.cons_zero,zero_mul,mul_zero,add_zero,Pi.zero_apply]
  have ax : N.mulVecLin axis∈D.range := by
    have m := member s
    rw [ds,map_smul] at m
    exact (Submodule.smul_mem_iff D.range cn).mp m
  have span : k ∙ N.mulVecLin axis=D.range := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr ax)
    rw [finrank_span_singleton live,finrank_range_mulVecLin]
    exact low
  let a : Vec k 5 := Fin.cons 0 p
  let t : Vec k 4 := Fin.cons 1 (0 : Vec k 3)
  have dt : differential A (Fin.cons 0 z) t=a := by
    funext j
    cases j using Fin.cases with
    | zero =>
      change ((2:k) • (A*ᵥFin.tail p)) ⬝ᵥ Fin.tail t=0
      rw [show Fin.tail t=0 from Fin.tail_cons ..,dotProduct_zero]
    | succ j =>
      change p 0*t j+p j*t 0=p j
      simp only [p,t,Fin.cons_zero,zero_mul,mul_one,zero_add]
  have ma : N.mulVecLin a∈k ∙ N.mulVecLin axis := span ▸ (dt ▸ member t)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp ma
  let tail := LinearMap.funLeft k k (@Fin.succ 4)
  let y := a-b • axis
  have ny : y∈N.mulVecLin.ker := by change N.mulVecLin (a-b • axis)=0;rw [map_sub,map_smul,hb,sub_self]
  have ty : tail y=p := by funext j;change p j-b*(0 : Vec k 4) j=p j;simp
  exact ⟨y,ny,ty⟩

omit [NeZero (2:k)] in
private theorem subspaceDim (W : Submodule k (Vec k 4)) (cap : finrank k W≤1) :
    dimAtMost (W : Set (Vec k 4)) 1 := by
  refine Or.inr ⟨finrank k W,subspace_affineDim W,?_⟩
  exact_mod_cast cap

/-- After the plane-base case of `Claim.planeInBase`, the rank-at-most-one stratum has dimension
at most one, for both four-output presentations of the count for a maximal linear singular
component. -/
theorem rankOneDimension (M : NormalForms k 4 4) (marked : M.vanishesOnPlaneConic 2)
    (noPlane : ¬containsPlane M.base) : dimAtMost {w | (jacobian M.outputs w).rank≤1} 1 := by
  obtain ⟨J,A,inj,sym,rk,plane⟩ := marked
  obtain ⟨e,N,mark,injN,outputs⟩ := planeConic_markedProjection M J A inj plane
  have live := liveAxis M noPlane J A inj e N mark outputs
  let U := A.mulVecLin.ker.map J
  let tail := LinearMap.funLeft k k (@Fin.succ 4)
  let V := (N.mulVecLin.ker.map tail).map e.toLinearMap
  have rankN : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj injN,finrank_fin_fun]
  have nk := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at nk
  have ak := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at ak
  have uDim := subspaceDim U ((Submodule.finrank_map_le J A.mulVecLin.ker).trans (show finrank k A.mulVecLin.ker≤1 by omega))
  have vDim := subspaceDim V ((Submodule.finrank_map_le e.toLinearMap (N.mulVecLin.ker.map tail)).trans ((Submodule.finrank_map_le tail N.mulVecLin.ker).trans
    (show finrank k N.mulVecLin.ker≤1 by omega)))
  apply dimAtMost_subset (d:=1) _ (dimAtMost_union (S:=(U : Set _)) (T:=(V : Set _)) (d:=1) uDim vDim)
  rintro w low
  change (jacobian M.outputs w).rank≤1 at low
  obtain ⟨z,hz⟩ := (markedPlane_iff_lowRank M J A inj sym plane w).mpr (low.trans (by decide))
  by_cases radical : A*ᵥz=0
  · exact Or.inl ⟨z,radical,hz⟩
  right
  let p : Vec k 4 := Fin.cons 0 z
  have ep : e p=w := (mark z).trans hz
  have lowp : (jacobian M.outputs (e p)).rank≤1 := by rwa [ep]
  exact ⟨p,projectedKernel M A sym e N live outputs z radical lowp,ep⟩

/-- All differential-rank strata needed for the translated coefficient
pencil, with the middle rank stratum contained in the marked plane. -/
theorem jacobianDimensions (M : NormalForms k 4 4) (marked : M.vanishesOnPlaneConic 2)
    (noPlane : ¬containsPlane M.base) (g : ℕ) :
    dimAtMost {p | (jacobian M.outputs p).rank≤g} ((g+1:ℕ):ℤ) := by
  have mono {S T : Set (Vec k 4)} {a b : ℕ} (sub : S⊆T) (bound : dimAtMost T a) (le : a≤b) : dimAtMost S b :=
    dimAtMost_of_affineDim_le _ ((affineDim_mono sub).trans ((affineDim_le_of_dimAtMost bound).trans (by exact_mod_cast le)))
  by_cases low : g≤1
  · exact mono (a:=1) (b:=g+1) (fun _ hx ↦ Nat.le_trans hx low)
      (rankOneDimension M marked noPlane) (Nat.succ_le_succ (Nat.zero_le g))
  by_cases two : g=2
  · subst g
    obtain ⟨J,A,inj,sym,_,plane⟩ := marked
    have dim : finrank k J.range=3 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..)
    apply dimAtMost_of_affineDim_le _
    apply (affineDim_mono (T:=(J.range : Set _)) (fun p hx ↦ (markedPlane_iff_lowRank M J A inj sym plane p).mpr hx)).trans
    rw [subspace_affineDim,dim]
  apply dimAtMost_of_affineDim_le _
  exact (affineDim_mono (Set.subset_univ _)).trans ((affineDim_univ _).le.trans (by exact_mod_cast (show 4≤g+1 by omega)))

end DimensionGrowth.PlaneConicFour
