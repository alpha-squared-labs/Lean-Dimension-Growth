/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicRegular
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryDirection
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveGridKernels
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! A common null direction of all active polar quadrics outside the
distinguished hyperplane descends to the ground field. Normalizing its
first coordinate leaves the original y and the whole tangent block fixed. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def transverseRadicalPolarKernel {K : Type} [Field K] {n : ℕ} (F : Poly K n) (A H : Submodule K (Vec K n)) : Prop :=
  ∃ z∉H,∀ a∈A,hessian F a *ᵥ z=0

theorem nineRankThree_conicGroundAxis {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)}
    {A : Submodule (Alg k) (Vec (Alg k) 9)} {R : ℕ} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (axis : transverseRadicalPolarKernel (geometric F) A (baseSpace H))
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (B : Fin 6 → Poly k 3)
    (span : ∀ v,v∈U ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (kill : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    ∃ W : Vec k 3 ≃ₗ[k] Vec k 3,(∀ t,W t 0=t 0) ∧ ∀ (a : M.mulVecLin.ker) (t : Vec k 3),
      a.val ⬝ᵥ quadricZeroCentreOutputs B (W t)=a.val ⬝ᵥ quadricZeroCentreOutputs B (W (flagTailLift (Fin.tail t))) := by
  let η := algebraMap k (Alg k)
  let d (a : M.mulVecLin.ker) := E.symm (a.val,0)
  let V (a : M.mulVecLin.ker) := (hessian F (d a)).mulVecLin.ker
  let T := ⨅ a,baseSpace (V a)
  have desc : baseSpace (planeFieldPoints k T)=T := baseSpace_of_galoisStable T (fun σ ↦
    congrArg SetLike.coe (show geometricPlaneAction 9 σ T=T by
      simp only [T,OrderIso.map_iInf,geometricPlaneAction_baseSpace]))
  obtain ⟨z,nz,ann⟩ := axis
  have hz : z∈T := by
    rw [show T=_ from rfl,Submodule.mem_iInf]
    intro a
    rw [show baseSpace (V a)=_ from hessianKernel_baseSpace F (d a)]
    exact ann _ (groundHessian_mem_radical hom flag ((span (d a)).mpr (by simp [d])) (kill a.val a.property))
  have outside : ¬planeFieldPoints k T≤H := fun sub ↦ nz ((Submodule.span_mono (Set.image_mono sub) : baseSpace (planeFieldPoints k T)≤baseSpace H) (show z∈baseSpace (planeFieldPoints k T) from (congrArg (fun W : Submodule (Alg k) (Vec (Alg k) 9) ↦ z∈W) desc).mpr hz))
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp outside
  have pk (a : M.mulVecLin.ker) : hessian F (d a)*ᵥp=0 := by
    have pp : p∈planeFieldPoints k (baseSpace (V a)) := (iInf_le (fun i ↦ baseSpace (V i)) a) (show extendVec η p∈T from hp)
    change p∈V a
    rwa [show planeFieldPoints k (baseSpace (V a))=V a from planeFieldPoints_extension _] at pp
  let y := (E p).2 0
  have ny : y≠0 := fun zero ↦ np ((hyper p).mpr zero)
  let v := y⁻¹ • (E p).2
  obtain ⟨W,form⟩ := normalAxisChange v (show v 0=1 from inv_mul_cancel₀ ny)
  let K := E.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 3))
  have unit : v 0=1 := inv_mul_cancel₀ ny
  have value (t : Vec k 3) : W (flagTailLift (Fin.tail t))=flagTailLift (Fin.tail t) := by
    rw [form,show Fin.tail (flagTailLift (Fin.tail t))=Fin.tail t from rfl,show (flagTailLift (Fin.tail t)) 0=0 from rfl,zero_smul,add_zero]
  refine ⟨W,fun t ↦ by rw [form];simp [flagTailLift,unit],?_⟩
  intro a t
  rw [←output,←output,value]
  let Q := polar F (d a)
  let D := hessian F (d a)
  have null : D*ᵥ K v=0 := by
    have rep : K (E p).2=p-E.symm ((E p).1,0) := by apply E.injective;simp [K];ext <;> simp
    change D*ᵥ K (y⁻¹ • (E p).2)=0
    rw [map_smul,mulVec_smul,rep,mulVec_sub,show D*ᵥp=0 from pk a,kill a.val a.property _ ((span _).mpr (by simp)),sub_zero,smul_zero]
  have qh := cubicPolar_homogeneous hom (d a)
  have matrix : quadricHessian k 9 Q=D := cubicHessianMap_apply hom (d a)
  let u := t 0 • K v
  have vanish : D*ᵥ u=0 := by rw [show u=_ from rfl,mulVec_smul,null,smul_zero]
  have ev := (quadricHessian_spec qh).2.2 u
  rw [show quadricHessian k 9 (polar F (d a))=D from matrix] at ev
  change u ⬝ᵥ (D*ᵥu)=2*eval u Q at ev
  rw [vanish,dotProduct_zero] at ev
  have zq : eval u Q=0 := (mul_eq_zero.mp ev.symm).resolve_left (NeZero.ne (2:k))
  change eval (K (W t)) Q=eval (K (flagTailLift (Fin.tail t))) Q
  rw [form,map_add,map_smul,show t 0 • K v=u from rfl,quadric_normalIncrement qh,matrix,vanish,zero_dotProduct,zq,add_zero,add_zero]

end DimensionGrowth
