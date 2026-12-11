/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Specialization of the joint polynomials on the actual inverse graph.
Both endpoints and the two untwisted normal coordinates are kept. -/
public noncomputable section
open Matrix MvPolynomial Finset
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}
local notation "p" => normalBaseArity m
variable (P : Pencil k m) (F : Poly k (m+2)) (a : Vec k 2) (h : Vec k (m+2)) (v : Vec k m)

/-- The scalar is the sum of the original pair. -/
theorem normalScalar_eval : eval (normalParameter a h v) (normalScalar k m)=a 0+a 1 := by
  simp only [normalParameter,normalScalar,aIx,map_add,eval_X,Fin.append_left]

private theorem eval_substitute {r n : ℕ} (x : Vec k r) (Q : Fin n → Poly k r) (f : Poly k n) :
    eval x (aeval Q f)=eval (fun i ↦ eval x (Q i)) f := by
  rw [map_aeval,show (eval x).comp (algebraMap k (Poly k r))=RingHom.id k from RingHom.ext fun c ↦ eval_C c]
  rfl

local notation "σ" => (a 0+a 1)
local notation "r" => (a 1/(a 0+a 1))
local notation "U" => ((a 0+a 1)*r*(1-r))
local notation "Z" => normalParameter a h v
private def normalPoint (t : Vec k 2) : Vec k (p+4) :=
  Fin.append (normalParameter a h v) (Fin.append t ![(a 0+a 1)⁻¹,(P.matrix t).det⁻¹])

private theorem normalScalar_geoEval (t : Vec k 2) : eval t (pencilPolynomial P).det=(P.matrix t).det := by
  rw [RingHom.map_det,eval_matrix]

private theorem normalRho_eval (t : Vec k 2) : eval (normalPoint P a h v t) (rho k m)=r := by
  simp only [normalPoint,normalParameter,rho,aIx,map_mul,eval_X,Fin.append_left,Fin.append_right,div_eq_mul_inv]
  rfl

private theorem normalSigma_eval (t : Vec k 2) : eval (normalPoint P a h v t) (sigma k m)=σ := by
  simp only [normalPoint,sigma,eval_rename,Function.comp_def,Fin.append_left,normalScalar_eval]

private theorem normalU_eval (t : Vec k 2) : eval (normalPoint P a h v t) (u k m)=U := by
  simp only [u,map_mul,map_sub,map_one,normalSigma_eval,normalRho_eval]

private theorem normalGrad_eval (t : Vec k 2) (i : Fin (m+2)) :
    eval (normalPoint P a h v t) (grad F i)=gradientAt F h i := by
  simp only [normalPoint,normalParameter,grad,hIx,eval_rename,Function.comp_def,Fin.append_left,Fin.append_right,gradientAt]

private theorem normalTangent_eval (t : Vec k 2) (i : Fin m) :
    eval (normalPoint P a h v t) (tangentLinear F P i)=eval t (P.b i)+σ⁻¹*(v i+U*gradientAt F h (i.castAdd 2)) := by
  simp only [tangentLinear,map_add,map_mul,normalU_eval,normalGrad_eval,eval_rename,eval_X,
    Function.comp_def]
  simp only [normalPoint,normalParameter,tIx,vIx,Fin.append_left,Fin.append_right]
  rfl

/-- The joint endpoint test specializes to the translated determinants. -/
theorem normalEndpointMask_eval (t : Vec k 2) :
    eval (Fin.append Z (Fin.append t ![σ⁻¹,(P.matrix t).det⁻¹])) (normalEndpointMask P)≠0 ↔
    rayEndpointPair P (back (m:=m) h) r t := by
  change eval (normalPoint P a h v t) (normalEndpointMask P)≠0 ↔ _
  simp only [normalEndpointMask,map_mul,eval_substitute,map_sub,map_add,map_one,normalRho_eval,eval_X,
    mul_ne_zero_iff,normalScalar_geoEval]
  simp only [normalPoint,normalParameter,tIx,hIx,Fin.append_right,Fin.append_left]
  rfl

/-- The value at both inverse coordinates is the unscaled determinant
phase after tangent Gauss integration and the shift of the normal frequency. -/
theorem normalPlanePolynomial_eval (t : Vec k 2) :
    eval (Fin.append Z (Fin.append t ![σ⁻¹,(P.matrix t).det⁻¹])) (normalPlanePolynomial F P)=
    σ*pencilPhase P (σ⁻¹ • (v+U • front (n:=2) (gradientAt F h))) 0 t +
      dot (U • back (m:=m) (gradientAt F h)) t := by
  change eval (normalPoint P a h v t) (normalPlanePolynomial F P)=_
  have adj (i j : Fin m) : eval t ((pencilPolynomial P).adjugate i j)=(P.matrix t).adjugate i j := by
    have eq := (eval t).map_adjugate (pencilPolynomial P)
    rw [eval_matrix] at eq
    exact congrFun (congrFun eq i) j
  simp only [normalPlanePolynomial,map_add,map_mul,map_sub,map_sum,eval_C,eval_X,normalSigma_eval,normalU_eval,
    normalTangent_eval,normalGrad_eval,eval_rename,Function.comp_def]
  simp only [normalPoint,normalParameter,tIx,Fin.append_right,Fin.append_left,adj]
  rw [pencilPhase,Matrix.inv_def,Ring.inverse_eq_inv]
  let y : Vec k m := fun i ↦ eval t (P.b i)+σ⁻¹*(v i+U*gradientAt F h (i.castAdd 2))
  let c := quad (P.matrix t).adjugate y
  let b : Vec k 2 := back (m:=m) (gradientAt F h)
  change σ*(eval t P.C - (4:k)⁻¹*(P.matrix t).det⁻¹*c)+U*(b ⬝ᵥ t)=
    σ*(eval t P.C+((0:Vec k 2) ⬝ᵥ t)-(4:k)⁻¹*quad ((P.matrix t).det⁻¹ • (P.matrix t).adjugate) y)+(U • b) ⬝ᵥ t
  rw [quad_smul_matrix,smul_dotProduct,smul_eq_mul,zero_dotProduct]
  dsimp only [c]; ring

end DimensionGrowth.Pencil
