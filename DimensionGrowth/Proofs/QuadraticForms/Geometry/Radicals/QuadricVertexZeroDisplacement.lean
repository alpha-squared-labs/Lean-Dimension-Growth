/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalEssential
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexBoundary
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroScalar
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreGauss

/-! Two independent rational linear conditions cut out the freely moving
zero-centre scale. The dimension of each residual coordinate space is four. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero
variable {k : Type} [Field k] {n N : ℕ}

def normalCoordinates : (k × Vec k 3) ≃ₗ[k] Vec k 4 where
  toFun a := Fin.cons a.1 a.2
  invFun t := (t 0,Fin.tail t)
  left_inv := by rintro ⟨y,z⟩; apply Prod.ext; exact rfl; exact funext (fun _ ↦ rfl)
  right_inv t := Fin.cons_self_tail t
  map_add' a b := by funext i;cases i using Fin.cases <;> rfl
  map_smul' c a := by funext i;cases i using Fin.cases <;> rfl

def boundaryFrame (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n :=
  ((LinearEquiv.refl k _).prodCongr normalCoordinates).trans L.symm

def head (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) : Dual k (Vec k n) :=
  (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 0).comp ((LinearMap.snd k _ _).comp L.toLinearMap)

def spatial (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) : Vec k n →ₗ[k] Vec k 3 :=
  LinearMap.pi fun i ↦ (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) i.succ).comp ((LinearMap.snd k _ _).comp L.toLinearMap)

theorem coordinates (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (a : Vec k N) (y : k) (z : Vec k 3) :
    ((head L).prod (spatial L)) (boundaryFrame L (a,y,z))=(y,z) := by
  change ((L (L.symm (a,Fin.cons y z))).2 0,Fin.tail ((L (L.symm (a,Fin.cons y z))).2))=_
  rw [L.apply_symm_apply]
  exact normalCoordinates.symm_apply_apply (y,z)

theorem boundaryValue (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (F : Poly k n) (M : Mat k N)
    (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C)
    (a : Vec k N) (z : Vec k 3) : eval (boundaryFrame L (a,0,z)) F=eval z (linearPullback flagTailLift C) := by
  change eval (L.symm (a,Fin.cons (0:k) z)) F=_
  rw [model,Fin.cons_zero,zero_mul,zero_mul,zero_add,zero_add,eval_linearPullback]
  apply congrArg (fun t ↦ eval t C)
  funext i;cases i using Fin.cases <;> rfl

def shiftMap (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N) (B : Vec k 4 →ₗ[k] Vec k N) :
    Vec k n →ₗ[k] Vec k N :=
  (((2:k) • M.mulVecLin).coprod B).comp L.toLinearMap

theorem shiftMap_onto [NeZero (2:k)] (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N)
    (B : Vec k 4 →ₗ[k] Vec k N) (onto : Function.Surjective (M.mulVecLin.range.mkQ.comp B)) :
    Function.Surjective (shiftMap L M B) := by
  intro z
  obtain ⟨t,ht⟩ := onto (M.mulVecLin.range.mkQ z)
  have mem : z-B t∈M.mulVecLin.range := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change M.mulVecLin.range.mkQ (z-B t)=0
    rw [map_sub,show M.mulVecLin.range.mkQ (B t)=_ from ht,sub_self]
  obtain ⟨x,ex⟩ := mem
  refine ⟨L.symm ((2:k)⁻¹ • x,t),?_⟩
  change ((2:k) • M.mulVecLin).coprod B (L (L.symm (_,t)))=_
  rw [L.apply_symm_apply]
  change (2:k) • M.mulVecLin ((2:k)⁻¹ • x)+B t=z
  rw [map_smul,smul_inv_smul₀ (NeZero.ne (2:k)),ex,sub_add_cancel]

theorem free_gradient [NeZero (2:k)] [NeZero (3:k)] (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C)
    (h : Vec k n) (a : Vec k N) :
    planeBaseZeroFree (boundaryFrame L) (gradientAt F h) a=head L h*(a ⬝ᵥ shiftMap L M B h) := by
  obtain ⟨⟨d,p⟩,rfl⟩ := L.symm.surjective h
  have plus : L.symm (d,p)+L.symm (a,0)=L.symm (d+a,p) := by rw [←map_add];simp
  have minus : L.symm (d,p)-L.symm (a,0)=L.symm (d-a,p) := by rw [←map_sub];simp
  have atZero : eval (0 : Vec k 4) C=0 := by simpa using ch.eval_smul (0:k) 0
  have der := MovingEightPair.cubic_direction_difference hom (L.symm (d,p)) (L.symm (a,0))
  rw [plus,minus,model,model,model,Pi.zero_apply,zero_mul,zero_mul,zero_add,zero_add,atZero,zero_add] at der
  have qm := DimensionGrowth.translate M sym d a (-1)
  have qp := DimensionGrowth.translate M sym d a 1
  simp only [neg_one_smul,←sub_eq_add_neg,neg_one_sq,one_mul,mul_neg,one_pow,mul_one,one_smul] at qm qp
  rw [qp,qm] at der
  have tzero : normalCoordinates ((0,0):k × Vec k 3)=0 := map_zero _
  change gradientAt F (L.symm (d,p)) ⬝ᵥ L.symm (a,normalCoordinates (0,0))=_
  rw [tzero,show head L (L.symm (d,p))=p 0 by change (L (L.symm (d,p))).2 0=_;rw [L.apply_symm_apply],
    show shiftMap L M B (L.symm (d,p))=(2:k) • (M*ᵥ d)+B p by change ((2:k) • M.mulVecLin).coprod B (L (L.symm _))=_;rw [L.apply_symm_apply];rfl]
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,sym.dotProduct_mulVec_comm (x:=a),dotProduct_comm d (M *ᵥ a)]
  change _ = p 0*(2*dot (M*ᵥ a) d+a ⬝ᵥ B p)
  rw [dotProduct_comm]
  have dadd : dot (d+a) (B p)=dot d (B p)+a ⬝ᵥ B p := add_dotProduct ..
  have dsub : dot (d-a) (B p)=dot d (B p)-a ⬝ᵥ B p := sub_dotProduct ..
  rw [dadd,dsub] at der
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  change 2*dot (L.symm (a,0)) (gradientAt F (L.symm (d,p)))=_
  linear_combination -der

end DimensionGrowth.QuadricVertexZero
