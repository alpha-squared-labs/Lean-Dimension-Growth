/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicBinaryTest
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryDirection
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveGridKernels
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! A common geometric null direction in the marked hyperplane descends
to its intersection with the three radical Hessian kernels. Its binary
coordinates vanish, so it spans the axis of the ground conic frame. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical

theorem nineRankThree_conicMarkedAxis {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} {R : ℕ} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (axis : transverseRadicalPolarKernel (geometric F) A (baseSpace U))
    (marked : ¬transverseRadicalPolarKernel (geometric F) A (baseSpace H))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (B : Fin 6 → Poly k 3) (V : QuadricConicFrame M B)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) : V.axis 0=0 := by
  let η := algebraMap k (Alg k)
  let d (i : Fin 3) := E.symm ((V.axes i).val,0)
  let P (i : Fin 3) := (hessian F (d i)).mulVecLin.ker
  let T := (⨅ i,baseSpace (P i))⊓baseSpace H
  have desc : baseSpace (planeFieldPoints k T)=T := baseSpace_of_galoisStable T (fun σ ↦
    congrArg SetLike.coe (show geometricPlaneAction 9 σ T=T by simp only [T,OrderIso.map_inf,OrderIso.map_iInf,geometricPlaneAction_baseSpace]))
  obtain ⟨z,nz,ann⟩ := axis
  have hz : z∈T := by
    refine ⟨?_,by_contra fun out ↦ marked ⟨z,out,ann⟩⟩
    change z∈⨅ i,baseSpace (P i)
    rw [Submodule.mem_iInf]
    intro i
    rw [show baseSpace (P i)=_ from hessianKernel_baseSpace F (d i)]
    exact ann _ (groundHessian_mem_radical hom flag ((span (d i)).mpr (by simp [d])) (kill _ (V.axes i).property))
  have outside : ¬planeFieldPoints k T≤U := fun sub ↦ nz ((Submodule.span_mono (Set.image_mono sub) : baseSpace (planeFieldPoints k T)≤baseSpace U)
    ((congrArg (fun W : Submodule (Alg k) (Vec (Alg k) 9) ↦ z∈W) desc).mpr hz))
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp outside
  change extendVec η p∈T at hp
  have ph : p∈H := (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension _) ▸ (show p∈planeFieldPoints k (baseSpace H) from hp.2)
  let q := (E p).2
  have nq : q≠0 := fun eq ↦ np ((span p).mpr eq)
  have zero (i : Fin 3) : veronese (Fin.tail (V.coordinates q)) i=0 := by
    let x := E.symm (0,q)
    let Q := polar F (d i)
    let D := hessian F (d i)
    have pk : p∈P i := by
      have pp : p∈planeFieldPoints k (baseSpace (P i)) := (iInf_le (fun j ↦ baseSpace (P j)) i) hp.1
      rwa [show planeFieldPoints k (baseSpace (P i))=P i from planeFieldPoints_extension _] at pp
    have rep : x=p-E.symm ((E p).1,0) := by apply E.injective;simp [x,q];ext <;> simp
    have null : D*ᵥx=0 := by
      rw [rep,mulVec_sub,show D*ᵥp=0 from pk,kill _ (V.axes i).property _ ((span _).mpr (by simp)),sub_zero]
    have spec := (quadricHessian_spec (cubicPolar_homogeneous hom (d i))).2.2 x
    rw [show quadricHessian k 9 (polar F (d i))=D from cubicHessianMap_apply hom _] at spec
    change x ⬝ᵥ (D*ᵥx)=2*eval x Q at spec
    rw [null,dotProduct_zero] at spec
    have vq := (mul_eq_zero.mp spec.symm).resolve_left (NeZero.ne (2:k))
    exact (V.output q i).symm.trans ((quadricRadicalOutput_eval M B (V.axes i) q).trans ((output _ _).symm.trans vq))
  have tail : Fin.tail (V.coordinates q)=0 := by
    funext i;fin_cases i
    · exact sq_eq_zero_iff.mp (zero 0)
    · exact sq_eq_zero_iff.mp (zero 2)
  let a := V.coordinates q 0
  have rep : q=a • V.axis := by
    apply V.coordinates.injective
    rw [map_smul,show V.coordinates V.axis=Fin.cons 1 0 from V.coordinates.apply_symm_apply _]
    funext i;cases i using Fin.cases with
    | zero => simp [a]
    | succ i => simpa only [Fin.tail,Pi.smul_apply,Fin.cons_succ,Pi.zero_apply,smul_zero] using congrFun tail i
  have na : a≠0 := fun eq ↦ nq (rep.trans (by rw [eq,zero_smul]))
  have head := (hyper p).mp ph
  change q 0=0 at head
  rw [rep,Pi.smul_apply,smul_eq_mul] at head
  exact (mul_eq_zero.mp head).resolve_left na

end DimensionGrowth
