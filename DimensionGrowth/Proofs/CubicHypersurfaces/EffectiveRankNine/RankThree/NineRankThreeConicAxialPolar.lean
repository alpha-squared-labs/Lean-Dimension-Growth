/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSilentSlope
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourCriticalGrid

/-! At an axial point the normal directional derivative follows from
the even difference of the original cubic over the residue field. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]

theorem quadricConic_axialNormalPolar (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (M : Mat k 6) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (z : Vec k 6) (u t : Vec k 3) (yu : u 0=0) (b : k) :
    eval (Fin.append z (b • u)) (polar F (Fin.append (0 : Vec k 6) t))=
      t 0*quad M z+b*(z ⬝ᵥ quadricAxialMixed B t u)+b^2*(gradientAt c u ⬝ᵥ t) := by
  let A := Fin.append (0 : Vec k 6) t
  let H := Fin.append z (b • u)
  have plus : A+H=Fin.append z (t+b • u) := by funext i;cases i using Fin.addCases <;> simp [A,H,-Fin.natAdd_eq_addNat]
  have minus : A-H=Fin.append (-z) (t-b • u) := by funext i;cases i using Fin.addCases <;> simp [A,H,-Fin.natAdd_eq_addNat]
  have delta := cubic_evenDifference hom A H
  rw [plus,minus,model,model,show A=Fin.append (0:Vec k 6) t from rfl,model] at delta
  have cd := cubic_evenDifference ch t (b • u)
  rw [(cubicPolar_homogeneous ch t).eval_smul,eval_polar_eq_dot_gradient,show dot t (gradientAt c u)=(gradientAt c u) ⬝ᵥ t from dotProduct_comm ..] at cd
  have inc (d : k) : quadricZeroCentreOutputs B (t+d • u)=quadricZeroCentreOutputs B t+d • quadricAxialMixed B t u+d^2 • quadricZeroCentreOutputs B u := by
    funext i
    simp only [quadricZeroCentreOutputs,quadricAxialMixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      quadric_normalIncrement (bh i),mulVec_smul,smul_dotProduct,(bh i).eval_smul]
  have ym : (t-b • u) 0=t 0 := by simp [yu]
  have yp : (t+b • u) 0=t 0 := by simp [yu]
  have neg : quad M (-z)=quad M z := by change (-z) ⬝ᵥ M*ᵥ(-z)=z ⬝ᵥ M*ᵥz;rw [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  have dz : quad M 0=0 := zero_dotProduct _
  simp only [quadricZeroCentreModel,ym,yp,neg,dz,mul_zero,
    show ∀ x y : Vec k 6,dot x y=x ⬝ᵥ y from fun _ _ ↦ rfl,dotProduct_zero,zero_add,
    inc,show t-b • u=t+(-b) • u from by rw [neg_smul,sub_eq_add_neg],add_dotProduct,smul_dotProduct,
    dotProduct_neg,smul_eq_mul,neg_sq,dotProduct_comm (quadricAxialMixed B t u) z] at delta
  rw [show t-b • u=t+(-b) • u from by rw [neg_smul,sub_eq_add_neg]] at cd
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -delta+cd

theorem quadricConic_axialSingular (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (z : Vec k 6) (u : Vec k 3) (yu : u 0=0) (bu : quadricZeroCentreOutputs B u=0) (cu : eval u c=0) (b : k)
    (pol : ∀ t : Vec k 3,t 0*quad M z+b*(z ⬝ᵥ quadricAxialMixed B t u)+b^2*(gradientAt c u ⬝ᵥ t)=0) :
    Fin.append z (b • u)∈singularCone F := by
  have bz : quadricZeroCentreOutputs B (b • u)=0 := by
    funext i;change eval (b • u) (B i)=0
    rw [(bh i).eval_smul,show eval u (B i)=0 from congrFun bu i,mul_zero]
  have yz : (b • u) 0=0 := by simp [yu]
  refine ⟨by rw [model,quadricZeroCentreModel,yz,zero_mul,bz,show dot (0:Vec k 6) z=0 from zero_dotProduct _,ch.eval_smul,cu,mul_zero,add_zero,add_zero],?_⟩
  change ∀ i : Fin (6+3),eval _ (pderiv i F)=0
  intro i
  cases i using Fin.addCases with
  | left i =>
    have grad := NineRankFour.tangentGradient hom M sym B bh c ch model (Fin.append z (b • u))
    rw [show front (n:=3) (Fin.append z (b • u))=z from funext (Fin.append_left z (b • u)),
      show back (m:=6) (Fin.append z (b • u))=b • u from funext (Fin.append_right z (b • u)),quadricZeroCentreShift,yz,mul_zero,zero_smul,bz,add_zero] at grad
    exact congrFun grad i
  | right i =>
    let e : Vec k 3 := Pi.single i 1
    have eq := (quadricConic_axialNormalPolar F hom M B bh c ch model z u e yu b).trans (pol e)
    rw [eval_polar_eq_dot_gradient] at eq
    change (∑ j : Fin (6+3),Fin.append (0:Vec k 6) e j * gradientAt F (Fin.append z (b • u)) j)=0 at eq
    change gradientAt F (Fin.append z (b • u)) (i.natAdd 6)=0
    simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,
      ←show ∀ v : Vec k 3,e ⬝ᵥ v=∑ j,e j*v j from fun _ ↦ rfl,e,single_dotProduct,one_mul] using eq

end DimensionGrowth
