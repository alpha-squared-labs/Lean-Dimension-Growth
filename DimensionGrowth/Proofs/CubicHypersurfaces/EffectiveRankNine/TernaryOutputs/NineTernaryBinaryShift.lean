/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The final linear shift of the six tangential coordinates in the nine-variable count with a
ground-field frame. It is performed over the ground field, including at a good residue prime. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k] [NeZero (2:k)]

private def binaryProjection : Vec k 3 →ₗ[k] Vec k 3 :=
  flagTailLift.comp (LinearMap.funLeft k k (Fin.succ : Fin 2 → Fin 3))

omit [NeZero (2:k)] in
private theorem projection_apply (t : Vec k 3) : binaryProjection t=![0,t 1,t 2] := by
  funext j;fin_cases j <;> rfl

private theorem mixedCoefficient (Q : Poly k 3) (hom : Q.IsHomogeneous 2) :
    ∃ R : Vec k 3 →ₗ[k] k,∀ t,eval t Q=eval (binaryProjection t) Q+t 0*R t := by
  let e : Vec k 3 := Pi.single 0 1
  let row := (quadricHessian k 3 Q)*ᵥe
  let R := (dotProductEquiv k (Fin 3) row).comp binaryProjection+
    eval e Q • (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0)
  refine ⟨R,?_⟩
  intro t
  have decomp : binaryProjection t+t 0 • e=t := by
    funext j;fin_cases j <;> simp [projection_apply,e]
  have expand := quadric_normalIncrement hom (binaryProjection t) (t 0 • e)
  rw [decomp,mulVec_smul,smul_dotProduct,smul_eq_mul,hom.eval_smul] at expand
  change eval t Q=eval (binaryProjection t) Q+t 0*(row ⬝ᵥ binaryProjection t+eval e Q*t 0)
  rw [expand]
  dsimp only [row]
  ring

/-- Complete the tangential square in the given presentation while
retaining its normal coordinates at both physical endpoints. -/
theorem binaryFrameOfTernary {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (M : Mat k 6) (B : Fin 6 → Poly k 3) (c : Poly k 3)
    (sym : M.IsSymm) (det : M.det≠0) (bh : ∀ i,(B i).IsHomogeneous 2)
    (P : Vec k n →ₗ[k] (Vec k 6 × Vec k 3)) (onto : Function.Surjective P)
    (form : ∀ v,eval v F=quadricZeroCentreModel M B (fun z ↦ eval z c) (P v).1 (P v).2) :
    ∃ (Q : Fin 6 → Poly k 3) (C₀ : Poly k 3) (T : Vec k n →ₗ[k] (Vec k 6 × Vec k 3)),
      (∀ i,(Q i).IsHomogeneous 2) ∧ C₀.IsHomogeneous 3 ∧
      quadricZeroCentreRestriction Q=quadricZeroCentreRestriction B ∧
      (∀ i (t : Vec k 3),eval t (Q i)=eval ![0,t 1,t 2] (Q i)) ∧
      Function.Surjective T ∧ (∀ v,(T v).2=(P v).2) ∧
      ∀ v,eval v F=quadricZeroCentreModel M Q (fun z ↦ eval z C₀) (T v).1 (T v).2 := by
  classical
  choose r read using fun i ↦ mixedCoefficient (B i) (bh i)
  let R := LinearMap.pi r
  let D := (2:k)⁻¹ • M⁻¹.mulVecLin.comp R
  let Q (i : Fin 6) := linearPullback (binaryProjection (k:=k)) (B i)
  have rankEq : quadricZeroCentreRestriction Q=quadricZeroCentreRestriction B := by
    funext i
    change linearPullback flagTailLift (linearPullback binaryProjection (B i))=_
    rw [←linearPullback_comp_apply]
    rfl
  have fixed (i) (t : Vec k 3) : eval t (Q i)=eval ![0,t 1,t 2] (Q i) := by
    simp only [Q,eval_linearPullback,projection_apply];rfl
  let Bv := quadricZeroCentreOutputs B
  let Qv := quadricZeroCentreOutputs Q
  have pair (t : Vec k 3) : Bv t=Qv t+t 0 • R t := by
    funext i;change eval t (B i)=eval t (Q i)+t 0*r i t
    simpa only [Q,eval_linearPullback] using read i t
  have gram (t : Vec k 3) : (2:k) • (M*ᵥD t)=R t := by
    change (2:k) • (M*ᵥ((2:k)⁻¹ • (M⁻¹*ᵥR t)))=R t
    rw [mulVec_smul,mulVec_mulVec,M.mul_nonsing_inv det.isUnit,one_mulVec,smul_smul,mul_inv_cancel₀ (NeZero.ne _),one_smul]
  obtain ⟨J,right⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let lift := J.comp ((-D).prod (LinearMap.id (R:=k) (M:=Vec k 3)))
  let C₀ := linearPullback lift F
  have residual (t : Vec k 3) : eval t C₀=t 0*quad M (-D t)+dot (Bv t) (-D t)+eval t c := by
    rw [show C₀=_ from rfl,eval_linearPullback,form]
    have h : P (lift t)=(-D t,t) := LinearMap.congr_fun right _
    rw [h];rfl
  let A := ((LinearMap.fst k (Vec k 6) (Vec k 3))+D.comp (LinearMap.snd k (Vec k 6) (Vec k 3))).prod (LinearMap.snd k (Vec k 6) (Vec k 3))
  have sur : Function.Surjective A := fun ⟨x,t⟩ ↦ ⟨(x-D t,t),Prod.ext (sub_add_cancel ..) rfl⟩
  refine ⟨Q,C₀,A.comp P,fun i ↦ homogeneous_linearPullback _ (bh i),homogeneous_linearPullback _ hom,
    rankEq,fixed,sur.comp onto,fun _ ↦ rfl,?_⟩
  intro z
  let x := (P z).1
  let t := (P z).2
  rw [form]
  change t 0*quad M x+dot (Bv t) x+eval t c=t 0*quad M (x+D t)+dot (Qv t) (x+D t)+eval t C₀
  have expand := Pencil.quad_expand M sym x (D t) 1
  simp only [one_smul,one_pow,one_mul] at expand
  have neg : quad M (-D t)=quad M (D t) := by
    change (-D t) ⬝ᵥ (M*ᵥ(-D t))=D t ⬝ᵥ (M*ᵥD t)
    rw [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [expand,residual,neg,pair,←gram t]
  simp only [show ∀ u w : Vec k 6,dot u w=u ⬝ᵥ w from fun _ _ ↦ rfl,
    dotProduct_add,dotProduct_neg,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [dotProduct_comm x (M*ᵥD t),dotProduct_comm (M*ᵥD t) (D t)]
  change _=t 0*(quad M x+2*1*((M*ᵥD t) ⬝ᵥ x)+D t ⬝ᵥ (M*ᵥD t))+_+
    (t 0*(D t ⬝ᵥ (M*ᵥD t))+_+eval t c)
  ring

/-- Recover the binary coefficient vector of the six-variable quadratic
block by removing every term divisible by its first normal coordinate. -/
theorem binaryBlockOfTernary {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (shape : ternaryBlock F 6 false) : ternaryBlock F 6 true := by
  obtain ⟨M,B,c,sym,det,bh,_,rank,_,P,onto,form⟩ := shape
  obtain ⟨Q,C₀,T,qh,ch,same,binary,sur,_,std⟩ := binaryFrameOfTernary hom M B c sym det bh P onto form
  refine ⟨M,Q,C₀,sym,det,qh,ch,?_,fun _ ↦ binary,T,sur,std⟩
  rwa [tailRestriction_eq Q,same,←tailRestriction_eq B]

end DimensionGrowth.NineRegular
