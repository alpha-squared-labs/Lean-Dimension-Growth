/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSparse
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicGround
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryDirection
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveGridKernels
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! Descent of the binary quotient for all conic-image flags. Its chosen
coordinates are used only to read the radical levels and their determinant.
The marked normal coordinate and the two physical endpoints stay fixed. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicQuotient {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} {R : ℕ} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (axis : transverseRadicalPolarKernel (geometric F) A (baseSpace U))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (span : ∀ v,v∈U ↔ (E v).2=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) : Nonempty (QuadricConicFrame M B) := by
  let η := algebraMap k (Alg k)
  let d (a : M.mulVecLin.ker) := E.symm (a.val,0)
  let V (a : M.mulVecLin.ker) := (hessian F (d a)).mulVecLin.ker
  let T := ⨅ a,baseSpace (V a)
  have desc : baseSpace (planeFieldPoints k T)=T := baseSpace_of_galoisStable T (fun σ ↦
    congrArg SetLike.coe (show geometricPlaneAction 9 σ T=T by simp only [T,OrderIso.map_iInf,geometricPlaneAction_baseSpace]))
  obtain ⟨z,nz,ann⟩ := axis
  have hz : z∈T := by
    rw [show T=_ from rfl,Submodule.mem_iInf]
    intro a
    rw [show baseSpace (V a)=_ from hessianKernel_baseSpace F (d a)]
    exact ann _ (groundHessian_mem_radical hom flag ((span (d a)).mpr (by simp [d])) (kill a.val a.property))
  have outside : ¬planeFieldPoints k T≤U := fun sub ↦ nz ((Submodule.span_mono (Set.image_mono sub) : baseSpace (planeFieldPoints k T)≤baseSpace U) (show z∈baseSpace (planeFieldPoints k T) from (congrArg (fun W : Submodule (Alg k) (Vec (Alg k) 9) ↦ z∈W) desc).mpr hz))
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp outside
  have pk (a : M.mulVecLin.ker) : hessian F (d a)*ᵥp=0 := by
    have pp : p∈planeFieldPoints k (baseSpace (V a)) := (iInf_le (fun i ↦ baseSpace (V i)) a) (show extendVec η p∈T from hp)
    change p∈V a
    rwa [show planeFieldPoints k (baseSpace (V a))=V a from planeFieldPoints_extension _] at pp
  obtain ⟨i,ni⟩ := Function.ne_iff.mp (fun eq ↦ np ((span p).mpr eq) : (E p).2≠0)
  let flip := LinearEquiv.funCongrLeft k k (Equiv.swap (0:Fin 3) i)
  let s := ((E p).2 i)⁻¹
  let u := s • flip ((E p).2)
  have unit : u 0=1 := by simpa [u,s,flip,LinearEquiv.funCongrLeft] using inv_mul_cancel₀ ni
  obtain ⟨W,wy⟩ := normalAxisChange u unit
  let L := flip.trans W.symm
  obtain ⟨frame,_⟩ := nineRankThree_conicFrame M rank B bh ess L (by
    intro a t
    let K := E.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 3))
    let v := (E p).2
    let D := hessian F (d a)
    have rep : K v=p-E.symm ((E p).1,0) := by apply E.injective;simp [K,v];ext <;> simp
    have null : D*ᵥK v=0 := by
      rw [rep,mulVec_sub,show D*ᵥp=0 from pk a,kill a.val a.property _ ((span _).mpr (by simp)),sub_zero]
    let r := (L t) 0 * s
    let t' := L.symm (flagTailLift (Fin.tail (L t)))
    have first : t=t'+r • v := by
      have e (x : Vec k 3) : L.symm x=flip.symm (W x) := rfl
      have w0 (b : Vec k 2) : W (flagTailLift b)=flagTailLift b := by
        rw [wy,show Fin.tail (flagTailLift b)=b from rfl,show (flagTailLift b) 0=0 from rfl,zero_smul,add_zero]
      calc
        t = L.symm (L t) := (L.symm_apply_apply t).symm
        _ = t'+r • v := by
          rw [e,wy,show t'=flip.symm (W (flagTailLift (Fin.tail (L t)))) from rfl,w0,map_add,map_smul,
            show u=s • flip v from rfl,map_smul,flip.symm_apply_apply,smul_smul]
    let Q := polar F (d a)
    have qh := cubicPolar_homogeneous hom (d a)
    have matrix : quadricHessian k 9 Q=D := cubicHessianMap_apply hom (d a)
    let b := r • K v
    have kb : D*ᵥb=0 := by rw [show b=_ from rfl,mulVec_smul,null,smul_zero]
    have eq := (quadricHessian_spec qh).2.2 b
    rw [show quadricHessian k 9 (polar F (d a))=D from matrix] at eq
    change b ⬝ᵥ (D*ᵥb)=2*eval b Q at eq
    rw [kb,dotProduct_zero] at eq
    have qb := (mul_eq_zero.mp eq.symm).resolve_left (NeZero.ne (2:k))
    rw [quadricRadicalOutput_eval,quadricRadicalOutput_eval,←output,←output]
    change eval (K t) Q=eval (K t') Q
    conv_lhs => rw [first,map_add,map_smul]
    rw [show r • K v=b from rfl,quadric_normalIncrement qh,matrix,kb,zero_dotProduct,qb,add_zero,add_zero])
  exact ⟨frame⟩

end DimensionGrowth
