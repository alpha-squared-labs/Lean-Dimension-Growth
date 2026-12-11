/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
import Mathlib.Algebra.MvPolynomial.Funext

/-! Integral finite differences read the matrix and outputs of an adapted
ternary block from its cubic. The common factor two avoids dividing in
the ring of integers. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.LargeTernaryCoordinates

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

def slice (F : Poly R (m+3)) (a : Vec ℤ m) : Poly R 3 :=
  aeval (Fin.append (fun i ↦ C (a i : R)) X) F

theorem slice_map (ρ : R →+* S) (F : Poly R (m+3)) (a : Vec ℤ m) :
    map ρ (slice F a)=slice (map ρ F) a := by
  unfold slice
  rw [map_aeval_eq_aeval_map_map]
  congr 2
  funext i
  cases i using Fin.addCases <;> simp

private theorem slice_eval {k : Type} [Field k] (F : Poly k (m+3)) (a : Vec ℤ m) (t : Vec k 3) :
    eval t (slice F a)=eval (Fin.append (fun i ↦ (a i : k)) t) F := by
  change aeval t (aeval _ F)=aeval _ F
  rw [comp_aeval_apply]
  congr 2
  funext i
  cases i using Fin.addCases <;> simp

def gram (F : Poly R (m+3)) : Matrix (Fin m) (Fin m) R :=
  let v (a : Vec ℤ m) := eval (Pi.single (0:Fin 3) (1:R)) (slice F a)
  fun i j ↦ v (Pi.single i 1+Pi.single j 1)-v (Pi.single i 1)-v (Pi.single j 1)+v 0

def outputs (F : Poly R (m+3)) (i : Fin m) : Poly R 3 :=
  slice F (Pi.single i 1)-slice F (-(Pi.single i 1))

def residual (F : Poly R (m+3)) : Poly R 3 := 2*slice F 0

def binaryPart (B : Fin m → Poly R 3) (i : Fin m) : Poly R 2 :=
  aeval (![0,X (0:Fin 2),X (1:Fin 2)] : Fin 3 → Poly R 2) (B i)

def columns (F : Poly R (m+3)) : Matrix (Fin m) (Fin 3) R :=
  fun i j ↦ (binaryPart (outputs F) i).coeff (binaryMomentIndices j)

def equation (M : Matrix (Fin m) (Fin m) R) (B : Fin m → Poly R 3) (c : Poly R 3) : Poly R (m+3) :=
  X (Fin.natAdd m 0) * rename (Fin.castAdd 3) (flagFrameQuadric M) +
    ∑ i, rename (Fin.natAdd m) (B i)*X (Fin.castAdd 3 i) + rename (Fin.natAdd m) c

theorem equation_map (ρ : R →+* S) (M : Matrix (Fin m) (Fin m) R) (B : Fin m → Poly R 3) (c : Poly R 3) :
    map ρ (equation M B c)=equation (M.map ρ) (fun i ↦ map ρ (B i)) (map ρ c) := by
  simp [equation,flagFrameQuadric,MvPolynomial.map_rename]

theorem outputs_map (ρ : R →+* S) (F : Poly R (m+3)) (i) :
    map ρ (outputs F i)=outputs (map ρ F) i := by simp [outputs,slice_map]

theorem residual_map (ρ : R →+* S) (F : Poly R (m+3)) :
    map ρ (residual F)=residual (map ρ F) := by simp [residual,slice_map]

theorem gram_map (ρ : R →+* S) (F : Poly R (m+3)) : (gram F).map ρ=gram (map ρ F) := by
  have ev (a : Vec ℤ m) : ρ (eval (Pi.single (0:Fin 3) (1:R)) (slice F a))=
      eval (Pi.single (0:Fin 3) (1:S)) (slice (map ρ F) a) := by
    rw [←slice_map,eval_map,←eval₂_id,hom_eval₂]
    simp only [RingHom.comp_id]
    congr 2
    funext i
    simp [Pi.single_apply]
  ext i j
  change ρ (_-_-_+_) = _
  simp only [gram,map_add,map_sub,ev]

theorem columns_map (ρ : R →+* S) (F : Poly R (m+3)) : (columns F).map ρ=columns (map ρ F) := by
  have restr (i) : map ρ (binaryPart (outputs F) i)=binaryPart (outputs (map ρ F)) i := by
    unfold binaryPart
    rw [map_aeval_eq_aeval_map_map,outputs_map]
    congr 2
    funext j
    fin_cases j <;> simp
  ext i j
  exact (coeff_map ..).symm.trans (congrArg (fun f : Poly S 2 ↦ f.coeff (binaryMomentIndices j)) (restr i))

variable {k : Type} [Field k]

theorem equation_eval (M : Mat k m) (B : Fin m → Poly k 3) (c : Poly k 3) (x : Vec k m) (t : Vec k 3) :
    eval (Fin.append x t) (equation M B c)=quadricZeroCentreModel M B (fun s ↦ eval s c) x t := by
  simp only [equation,map_add,map_mul,map_sum,eval_X,eval_rename,Function.comp_def,
    Fin.append_left,Fin.append_right,flagFrameQuadric_eval]
  rfl

/-- The coefficients read from a normalized model are exactly twice
its given coefficients. The identity is an identity of polynomials. -/
theorem recover [Infinite k] (F : Poly k (m+3)) (M : Mat k m) (sym : M.IsSymm)
    (B : Fin m → Poly k 3) (c : Poly k 3)
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) :
    gram F=(2:k) • M ∧ (∀ i,outputs F i=2*B i) ∧ residual F=2*c ∧
      2*F=equation (gram F) (outputs F) (residual F) := by
  let e (i : Fin m) : Vec k m := Pi.single i 1
  have sing (i : Fin m) : (fun j ↦ (((Pi.single i 1 : Vec ℤ m) j):k))=e i := by
    funext j; simp [e,Pi.single_apply]
  have plus (i j : Fin m) : (fun a ↦ (((Pi.single i 1 + Pi.single j 1 : Vec ℤ m) a):k))=e i+e j := by
    funext a; simp only [Pi.add_apply,Int.cast_add,congrFun (sing i),congrFun (sing j)]
  have minus (i : Fin m) : (fun a ↦ (((-Pi.single i 1 : Vec ℤ m) a):k))= -e i := by
    funext a; simp only [Pi.neg_apply,Int.cast_neg,congrFun (sing i)]
  have z : (fun a ↦ (((0 : Vec ℤ m) a):k))=0 := by ext; simp
  have gr : gram F=(2:k) • M := by
    ext i j
    simp only [gram,slice_eval,plus,sing,z,form,quadricZeroCentreModel,Pi.single_eq_same,
      one_mul]
    change ((e i+e j) ⬝ᵥ M *ᵥ (e i+e j) + _ ⬝ᵥ (e i+e j) + _ -
      (e i ⬝ᵥ M *ᵥ e i + _ ⬝ᵥ e i + _) - (e j ⬝ᵥ M *ᵥ e j+_ ⬝ᵥ e j+_) +
      (0 ⬝ᵥ M *ᵥ 0 + _ ⬝ᵥ 0 + _))=2*M i j
    simp only [mulVec_add,add_dotProduct,dotProduct_add,e,single_one_dotProduct,mulVec_single_one,
      col_apply,zero_dotProduct,dotProduct_zero,sym.apply j i]
    ring
  have bs (i : Fin m) : outputs F i=2*B i := by
    apply MvPolynomial.funext
    intro t
    simp only [outputs,map_sub,slice_eval,minus,sing,form,quadricZeroCentreModel,map_mul,map_ofNat]
    change _* (e i ⬝ᵥ M *ᵥ e i)+_ ⬝ᵥ e i + _ -
      (_*((-e i) ⬝ᵥ M *ᵥ (-e i))+_ ⬝ᵥ (-e i)+_)=_
    simp only [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,e,dotProduct_single_one,quadricZeroCentreOutputs]
    ring
  have cs : residual F=2*c := by
    apply MvPolynomial.funext
    intro t
    simp only [residual,map_mul,map_ofNat,slice_eval,z,form,quadricZeroCentreModel]
    change _*(t 0*(0 ⬝ᵥ M *ᵥ 0)+_ ⬝ᵥ 0+_)=_
    simp
  refine ⟨gr,bs,cs,?_⟩
  apply MvPolynomial.funext
  intro u
  rw [←Fin.append_castAdd_natAdd (f:=u),map_mul,map_ofNat,equation_eval,form,quadricZeroCentreModel,
    quadricZeroCentreModel,gr,cs]
  simp only [map_mul,map_ofNat]
  have scale (x : Vec k m) : quad ((2:k) • M) x=2*quad M x := by
    change x ⬝ᵥ ((2:k) • M) *ᵥ x=2*(x ⬝ᵥ M *ᵥ x)
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [scale]
  have bo (t : Vec k 3) : quadricZeroCentreOutputs (outputs F) t=(2:k) • quadricZeroCentreOutputs B t := by
    funext i
    simp [quadricZeroCentreOutputs,bs]
  rw [bo]
  simp only [show ∀ v w : Vec k m,dot ((2:k) • v) w=2*dot v w from fun v w ↦ smul_dotProduct ..]
  ring

end DimensionGrowth.LargeTernaryCoordinates
