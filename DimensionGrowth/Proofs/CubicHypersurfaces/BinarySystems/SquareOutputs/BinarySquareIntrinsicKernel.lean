/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareMixedTranslations
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareMixedTranslations
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext

/-! In effective dimension eight, a four-dimensional singular cone
determines both the binary normal quotient and the translating three-space. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame
variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
  {U V : Submodule k (Vec k n)} (M : SquareFrame F U) (N : SquareFrame F V)

omit [CharZero k] in
private theorem binaryComplement {z : Vec k 2} (nz : z≠0) :
    ∃ y : Vec k 2,∀ t,∃ a b : k,t=a • z+b • y := by
  have ne : (k ∙ z)≠⊤ := by
    intro eq
    have h := finrank_span_singleton (K:=k) nz
    rw [eq,finrank_top,finrank_fin_fun] at h
    omega
  obtain ⟨y,_,ny⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr ne)
  have full : (k ∙ z)⊔(k ∙ y)=⊤ := Submodule.eq_of_le_of_finrank_eq le_top
    ((Submodule.finrank_sup_span_singleton ny).trans (by rw [finrank_span_singleton nz,finrank_top,finrank_fin_fun]))
  refine ⟨y,fun t ↦ ?_⟩
  obtain ⟨x,hx,w,hw,eq⟩ := Submodule.mem_sup.mp (show t∈(k ∙ z)⊔(k ∙ y) from full ▸ Submodule.mem_top)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a,b,eq.symm⟩

/-- Two distinct binary quotients have at most a one-dimensional common
family of translation quadrics: such a quadric depends on only one of
the first quotient's two coordinates. -/
theorem intersection_le_one (neq : M.L.ker≠N.L.ker) : finrank k (U⊓V : Submodule k (Vec k n))≤1 := by
  have missing : ¬N.L.ker≤M.L.ker := by
    intro le
    apply neq
    apply (Submodule.eq_of_le_of_finrank_eq le ?_).symm
    have a := M.L.finrank_range_add_finrank_ker
    have b := N.L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr M.onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at a
    rw [LinearMap.range_eq_top.mpr N.onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at b
    omega
  obtain ⟨w,hw,hz⟩ := not_le_iff_exists_mem_notMem.mp missing
  have nw : N.L w=0 := hw
  have nz : M.L w≠0 := hz
  obtain ⟨y,span⟩ := binaryComplement nz
  obtain ⟨y₀,hy⟩ := M.onto y
  let j := Submodule.inclusion (show (U⊓V : Submodule k (Vec k n))≤U from inf_le_left)
  let f := (aeval (R:=k) y).toLinearMap.comp (M.D.comp j)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u zero
    let v : V := ⟨u.val,u.property.2⟩
    have same (x : Vec k n) : eval (M.L x) (M.D (j u))=eval (N.L x) (N.D v) := by
      have h := (M.trans x (j u)).symm.trans (N.trans x v)
      exact add_left_cancel h
    have pzero : eval y (M.D (j u))=0 := zero
    have vanish : M.D (j u)=0 := by
      apply MvPolynomial.funext
      intro t
      obtain ⟨a,b,rfl⟩ := span t
      have input : M.L (a • w+b • y₀)=a • M.L w+b • y := by simp [hy]
      rw [←input,same,map_add,map_smul,nw,smul_zero,zero_add,←same,map_smul,hy,(M.quad _).eval_smul,pzero,mul_zero,map_zero]
    have eq : j u=0 := M.inj (vanish.trans (map_zero _).symm)
    exact Subtype.ext (congrArg (fun v : U ↦ v.val) eq)
  calc finrank k ↥(U⊓V) = finrank k f.range := (LinearMap.finrank_range_of_inj inj).symm
       _ ≤ finrank k k := Submodule.finrank_le _
       _ = 1 := finrank_self k

theorem polar_eq (hom : F.IsHomogeneous 3) (u : U) : polar F u.val=linearPullback M.L (M.D u) := by
  have sh (x) : eval (x+u.val) F=eval x F+eval x (linearPullback M.L (M.D u)) := by rw [eval_linearPullback,M.trans]
  have sing := singular_shift hom (homogeneous_linearPullback M.L (M.quad u)) sh
  apply MvPolynomial.funext
  intro x
  have h := cubicMixedAddition hom x u.val
  have last : eval u.val (polar F x)=0 := by
    rw [eval_polar_eq_dot_gradient,show gradientAt F u.val=0 from funext sing.2]
    simp [dot]
  rw [sh,sing.1,last,add_zero,add_zero] at h
  exact (add_left_cancel h).symm

/-- The binary normal kernel and the whole free three-space are intrinsic
when the cubic is effective and the singular cone has dimension at most four. -/
theorem unique_of_small_singular (hom : F.IsHomogeneous 3) (eff : effective F=n)
    (sing : affineDim (singularCone F)≤4) (du : finrank k U=3) (dv : finrank k V=3) :
    M.L.ker=N.L.ker ∧ U=V := by
  have same : M.L.ker=N.L.ker := by
    by_contra neq
    have ub := (affineDim_mono (M.sum_singular_of_distinct_kernels N du neq hom)).trans sing
    rw [subspace_affineDim] at ub
    have bound : finrank k ↥(U⊔V)≤4 := by exact_mod_cast ub
    have ib := M.intersection_le_one N neq
    have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
    omega
  refine ⟨same,Submodule.eq_of_le_of_finrank_eq ?_ (du.trans dv.symm)⟩
  obtain ⟨R,right⟩ := N.L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr N.onto)
  have inverse (x) : N.L (R x)=x := DFunLike.congr_fun right x
  let T := M.L.comp R
  have read (x) : T (N.L x)=M.L x := by
    have ker : x-R (N.L x)∈N.L.ker := by change N.L (x-R (N.L x))=0;rw [map_sub,inverse,sub_self]
    have h : x-R (N.L x)∈M.L.ker := same ▸ ker
    exact (sub_eq_zero.mp (show M.L x-M.L (R (N.L x))=0 by rw [←map_sub];exact h)).symm
  intro x hx
  let u : U := ⟨x,hx⟩
  have member : linearPullback T (M.D u)∈N.D.range := N.quadrics dv ▸ homogeneous_linearPullback T (M.quad _)
  obtain ⟨v,eq⟩ := member
  have identity : polar F x=polar F v.val := by
    rw [M.polar_eq hom u,N.polar_eq hom v,eq]
    exact MvPolynomial.funext fun t ↦ by rw [eval_linearPullback,eval_linearPullback,eval_linearPullback,read]
  let P := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dim := (vertex_kernel_rank F).2
  have ker : P.ker=⊥ := Submodule.finrank_eq_zero.mp (by change finrank k (LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F)))=0;omega)
  exact (LinearMap.ker_eq_bot.mp ker identity) ▸ v.property

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
