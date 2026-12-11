/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRadicalPairing
import all DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TransverseSectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A ground-field linear change of variables for the residual quadratic.
The transverse coordinates stay fixed and the nondegenerate quadratic
block may have dimension zero. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem planeBase_quadraticBlock {k V : Type} [Field k] [NeZero (2:k)]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {n d : ℕ}
    (N : Vec k n →ₗ[k] V) (onto : Function.Surjective N) (D : Poly k n) (hD : D.IsHomogeneous 2)
    (size : finrank k (restrictedMatrixRadical (quadricHessian k n D) N.ker)=finrank k V)
    (rank : finrank k V+d=finrank k N.ker)
    (transverse : N.ker ⊓ (quadricHessian k n D).mulVecLin.ker=⊥) :
    ∃ (T : (Dual k V × (V × Vec k d)) ≃ₗ[k] Vec k n) (G : Mat k d),
      G.IsSymm ∧ IsUnit G ∧ ∀ a t u, N (T (a,t,u))=t ∧
        eval (T (a,t,u)) D=a t+(2:k)⁻¹*(u ⬝ᵥ G *ᵥ u) := by
  let B := quadricHessian k n D
  have sym : B.IsSymm := (quadricHessian_spec hD).1
  let R := restrictedMatrixRadical B N.ker
  obtain ⟨E,pair⟩ := planeBase_radicalPairing N onto B size transverse
  let A := R.subtype.comp E.symm.toLinearMap
  have normal (a) : N (A a)=0 := ((mem_restrictedMatrixRadical ..).mp (E.symm a).property).1
  have cross (a) (x) : x ⬝ᵥ B *ᵥ A a = a (N x) := by
    change x ⬝ᵥ B *ᵥ (E.symm a : Vec k n)=_
    simpa only [E.apply_symm_apply] using (pair (E.symm a) x).symm
  obtain ⟨S,sec⟩ := N.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have sectionAt (t) : N (S t)=t := DFunLike.congr_fun sec t
  obtain ⟨W,col,unit⟩ := flag_nondegenerate_frame B sym N.ker (by rw [size,rank])
  let G := Wᵀ*B*W
  have symG : G.IsSymm := by
    change (Wᵀ*B*W)ᵀ=Wᵀ*B*W
    simp [Matrix.transpose_mul,sym.eq,Matrix.mul_assoc]
  have inside (u : Vec k d) : N (W *ᵥ u)=0 := by
    have le : W.mulVecLin.range≤N.ker := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact col i)
    exact le (LinearMap.mem_range_self W.mulVecLin u)
  have gram (x y : Vec k d) : (W *ᵥ x) ⬝ᵥ B *ᵥ (W *ᵥ y)=x ⬝ᵥ G *ᵥ y := by
    rw [dotProduct_comm (W *ᵥ x),←Matrix.dotProduct_transpose_mulVec W x (B *ᵥ (W *ᵥ y)),mulVec_mulVec,mulVec_mulVec]
  let f := S.dualMap.comp ((dotProductEquiv k (Fin n)).toLinearMap.comp B.mulVecLin)
  have read (v : Vec k n) (t : V) : f v t=S t ⬝ᵥ B *ᵥ v := by
    change (B *ᵥ v) ⬝ᵥ S t=_
    exact dotProduct_comm ..
  let corr := ((2:k)⁻¹ • (f.comp S)).coprod (f.comp W.mulVecLin)
  have adjust (t : V) (u : Vec k d) :
      corr (t,u) t=(2:k)⁻¹*(S t ⬝ᵥ B *ᵥ S t)+S t ⬝ᵥ B *ᵥ (W *ᵥ u) := by
    change (2:k)⁻¹*(f (S t) t)+f (W *ᵥ u) t=_
    rw [read,read]
  let J := A.coprod ((S.coprod W.mulVecLin)-A.comp corr)
  have frame (a : Dual k V) (t : V) (u : Vec k d) :
      J (a,t,u)=S t+W *ᵥ u+A (a-corr (t,u)) := by
    change A a+(S t+W *ᵥ u-A (corr (t,u)))=_
    rw [map_sub];abel
  have coordinates (a : Dual k V) (t : V) (u : Vec k d) : N (J (a,t,u))=t := by
    rw [frame,map_add,map_add,sectionAt,inside,normal,add_zero,add_zero]
  have inj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,t,u⟩ hz
    have ht := coordinates a t u
    rw [hz,map_zero] at ht
    subst t
    have dead := hz
    rw [frame,S.map_zero,zero_add] at dead
    have kill : G *ᵥ u=0 := by
      apply dotProduct_eq_zero
      intro x
      have eq := congrArg (fun v : Vec k n ↦ (W *ᵥ x) ⬝ᵥ B *ᵥ v) dead
      simp only [mulVec_add,dotProduct_add,cross,inside,map_zero,add_zero,mulVec_zero,dotProduct_zero] at eq
      exact (dotProduct_comm ..).trans ((gram x u).symm.trans eq)
    have hu := Matrix.mulVec_injective_iff_isUnit.mpr unit (kill.trans (mulVec_zero G).symm)
    subst u
    simp only [mulVec_zero,zero_add,show ((0:V),(0:Vec k d))=0 from rfl,map_zero,sub_zero] at dead
    have one : Function.Injective A := Subtype.val_injective.comp E.symm.injective
    have ha := one (dead.trans A.map_zero.symm)
    exact Prod.ext ha rfl
  have dim := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at dim
  have eqDim : finrank k (Dual k V × (V × Vec k d))=finrank k (Vec k n) := by
    simp only [Module.finrank_prod,Subspace.dual_finrank_eq,finrank_fin_fun]
    omega
  let T := LinearEquiv.ofBijective J ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqDim).mp inj⟩
  refine ⟨T,G,symG,unit,fun a t u ↦ ⟨coordinates a t u,?_⟩⟩
  have diagonal (v : Vec k n) : v ⬝ᵥ B *ᵥ v=2*eval v D := (quadricHessian_spec hD).2.2 v
  have iso (b : Dual k V) : eval (A b) D=0 := by
    have h := diagonal (A b)
    rw [cross,normal,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (NeZero.ne (2:k))
  change eval (J (a,t,u)) D=_
  rw [frame,quadric_normalIncrement hD,iso,add_zero,dotProduct_comm,cross,map_add,sectionAt,inside,add_zero,
    LinearMap.sub_apply,adjust,quadric_normalIncrement hD,dotProduct_comm]
  have h1 := diagonal (S t)
  have h2 := diagonal (W *ᵥ u)
  rw [gram] at h2
  change _+((S t) ⬝ᵥ B *ᵥ (W *ᵥ u))+_+_ = _
  rw [h1]
  field_simp [NeZero.ne (2:k)]
  linear_combination -h2

end DimensionGrowth
