/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSegreResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import Mathlib.Algebra.MvPolynomial.Funext

/-! The quadrics through two skew base lines in four normal variables
are mixed binary forms. Four independent outputs form a basis of this
space, so the corresponding cubic has the Segre presentation with its
actual quaternary residual. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem quaternaryBaseLine_values {f : ℕ} (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (base : linearPoints U⊆M.base) (y : Vec k 4) (hy : y∈U) : M.mapValue y=0 := by
  by_cases zero : y=0
  · exact zero ▸ M.quadraticValue_origin
  let p := Projectivization.mk k y zero
  obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep k y zero
  have rep : (s:k) • y=p.rep := hs
  have val := base (show p∈linearPoints U from (show p.rep∈U from rep ▸ U.smul_mem (s:k) hy))
  change M.mapValue p.rep=0 at val
  rw [←rep,M.quadraticValue_scale] at val
  exact (smul_eq_zero.mp val).resolve_left (pow_ne_zero _ s.ne_zero)

private theorem skew_frame {f : ℕ} (M : NormalForms k 4 f) (skew : twoSkew M.base) :
    ∃ e : Vec k 4 ≃ₗ[k] Vec k 4,∀ z : Vec k 4,
      M.mapValue (e ![z 0,z 1,0,0])=0 ∧ M.mapValue (e ![0,0,z 2,z 3])=0 := by
  obtain ⟨U,V,u,v,disj,base⟩ := skew
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [disj,finrank_bot,add_zero,u,v] at dim
  have compl : IsCompl U V := ⟨disjoint_iff.mpr disj,codisjoint_iff.mpr
    (Submodule.eq_top_of_finrank_eq (dim.trans (finrank_fin_fun k).symm))⟩
  let A := (finBasisOfFinrankEq k U u).equivFun.symm
  let B := (finBasisOfFinrankEq k V v).equivFun.symm
  let S := MovingEightRayFrame.split (k:=k) 2 2
  let E := (A.prodCongr B).trans (U.prodEquivOfIsCompl V compl)
  refine ⟨S.trans E,fun z ↦ ?_⟩
  have left : S ![z 0,z 1,0,0]=(![z 0,z 1],0) := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have right : S ![0,0,z 2,z 3]=(0,![z 2,z 3]) := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  change M.mapValue (E (S _))=0 ∧ M.mapValue (E (S _))=0
  rw [left,right]
  constructor
  · apply quaternaryBaseLine_values M U (fun _ h ↦ base (Or.inl h))
    change (A ![z 0,z 1]).val+(B 0).val∈U
    simp
  · apply quaternaryBaseLine_values M V (fun _ h ↦ base (Or.inr h))
    change (A 0).val+(B ![z 2,z 3]).val∈V
    simp

private theorem skewTransform [Infinite k] [NeZero (2:k)] {f : ℕ} (M : NormalForms k 4 f) (skew : twoSkew M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Matrix (Fin f) (Fin 4) k), Function.Injective Aᵀ.mulVecLin ∧
      ∀ z c,dot c (M.mapValue (e z))=dot (Aᵀ*ᵥc) (segreFourValues z) := by
  obtain ⟨e,axes⟩ := skew_frame M skew
  let Q (i) := linearPullback e.toLinearMap (M.outputs i)
  let H i := quadricHessian k 4 (Q i)
  let A : Matrix (Fin f) (Fin 4) k := fun i ↦ ![H i 0 2,H i 0 3,H i 1 2,H i 1 3]
  have tensor (z : Vec k 4) : M.mapValue (e z)=A*ᵥsegreFourValues z := by
    let x : Vec k 4 := ![z 0,z 1,0,0]
    let y : Vec k 4 := ![0,0,z 2,z 3]
    have sum : x+y=z := by funext i; fin_cases i <;> simp [x,y]
    funext i
    have hx : eval x (Q i)=0 := (eval_linearPullback e.toLinearMap x _).trans (congrFun (axes z).1 i)
    have hy : eval y (Q i)=0 := (eval_linearPullback e.toLinearMap y _).trans (congrFun (axes z).2 i)
    change eval (e z) (M.outputs i)=_
    refine (eval_linearPullback e.toLinearMap z (M.outputs i)).symm.trans ?_
    change eval z (Q i)=_
    rw [←sum,quadric_normalIncrement (homogeneous_linearPullback e.toLinearMap (M.quadratic i)),hx,hy,zero_add,add_zero,sum]
    change (H i*ᵥy) ⬝ᵥ x=(A*ᵥsegreFourValues z) i
    simp [x,y,A,mulVec,dotProduct,Fin.sum_univ_four,segreFourValues]
    ring
  have transform (z : Vec k 4) (c : Vec k f) : dot c (M.mapValue (e z))=dot (Aᵀ*ᵥc) (segreFourValues z) := by
    rw [tensor]
    change c ⬝ᵥ (A*ᵥsegreFourValues z)=(Aᵀ*ᵥc) ⬝ᵥ segreFourValues z
    rw [dotProduct_comm (Aᵀ*ᵥc),dotProduct_transpose_mulVec]
  have inj : Function.Injective Aᵀ.mulVecLin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro c zero
    apply M.independent.fintypeLinearCombination_injective
    rw [map_zero]
    apply MvPolynomial.funext
    intro z
    have val := transform (e.symm z) c
    rw [e.apply_symm_apply,show Aᵀ*ᵥc=0 from zero,show dot (0 : Vec k 4) _=0 from zero_dotProduct _] at val
    simpa [Fintype.linearCombination_apply,smul_eq_C_mul,dot,NormalForms.mapValue,dotProduct] using val))
  exact ⟨e,A,inj,transform⟩

/-- All quadrics through two skew projective lines belong to the
four-dimensional space of bilinear forms on the two factors. -/
theorem twoSkew_outputBound [CharZero k] {f : ℕ} (M : NormalForms k 4 f) (skew : twoSkew M.base) : f≤4 := by
  obtain ⟨_,_,inj,_⟩ := skewTransform M skew
  simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

/-- A four-output model with two skew lines in its base admits the
standard Segre output coordinates and a homogeneous quaternary
residual in the original surjective presentation. -/
theorem twoSkew_segrePresentation_of_odd [Infinite k] [NeZero (2:k)] (F : Poly k n) (M : NormalForms k 4 4)
    (model : M.hasModel F) (skew : twoSkew M.base) : ∃ G : Poly k 4,G.IsHomogeneous 3 ∧
      presents F (fun z : Vec k 4 × Vec k 4 ↦ dot z.1 (segreFourValues z.2)+eval z.2 G) := by
  obtain ⟨e,A,inj,transform⟩ := skewTransform M skew
  obtain ⟨L,sur,values⟩ := model
  let B := Aᵀ.mulVecLin.prodMap e.symm.toLinearMap
  refine ⟨linearPullback e.toLinearMap M.residual,homogeneous_linearPullback e.toLinearMap M.cubic,
    B.comp L,((LinearMap.injective_iff_surjective.mp inj).prodMap e.symm.surjective).comp sur,fun x ↦ ?_⟩
  rw [values]
  change dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual=
    dot (Aᵀ*ᵥ(L x).1) (segreFourValues (e.symm (L x).2))+eval (e.symm (L x).2) (linearPullback e.toLinearMap M.residual)
  rw [eval_linearPullback,←transform]
  simp

/-- Characteristic-zero instance for the original number-field reduction. -/
theorem twoSkew_segrePresentation [CharZero k] (F : Poly k n) (M : NormalForms k 4 4)
    (model : M.hasModel F) (skew : twoSkew M.base) : ∃ G : Poly k 4,G.IsHomogeneous 3 ∧
      presents F (fun z : Vec k 4 × Vec k 4 ↦ dot z.1 (segreFourValues z.2)+eval z.2 G) :=
  twoSkew_segrePresentation_of_odd F M model skew

/-- The two-skew-line alternative in `Claim.skewLinesOrConic` is a four-normal Segre model
over the algebraic closure of the number field, with the original cubic
pulled back through a surjective linear map. -/
theorem geomNormal_twoSkew_segrePresentation {K : Type} [Field K] [CharZero K] (F : Poly K n)
    (shape : geomNormal F 4 4 (fun M ↦ twoSkew M.base)) : ∃ G : Poly (Alg K) 4,G.IsHomogeneous 3 ∧
      presents (geometric F) (fun z : Vec (Alg K) 4 × Vec (Alg K) 4 ↦ dot z.1 (segreFourValues z.2)+eval z.2 G) := by
  obtain ⟨M,pres,skew⟩ := shape
  exact twoSkew_segrePresentation _ M pres skew

end DimensionGrowth
