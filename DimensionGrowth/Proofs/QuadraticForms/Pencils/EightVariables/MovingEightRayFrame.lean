/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.Tactic

/-! Change both binary frames of the moving pencil over the residue
field. The free output coordinates transform contragrediently to the
normal frame, preserving the displayed equation and both endpoint opens. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.MovingEightRayFrame
open MovingEightPair
variable {k : Type} [Field k]

def split (m n : ℕ) : Vec k (m+n) ≃ₗ[k] Vec k m × Vec k n :=
  { (Fin.appendEquiv (α:=k) m n).symm with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

def block {m n : ℕ} (e : Vec k m ≃ₗ[k] Vec k m) (f : Vec k n ≃ₗ[k] Vec k n) :
    Vec k (m+n) ≃ₗ[k] Vec k (m+n) := (split m n).trans ((e.prodCongr f).trans (split m n).symm)

theorem block_apply {m n : ℕ} (e : Vec k m ≃ₗ[k] Vec k m) (f : Vec k n ≃ₗ[k] Vec k n) (x : Vec k (m+n)) :
    block e f x = Fin.append (e (front x)) (f (back x)) := rfl

theorem block_append {m n : ℕ} (e : Vec k m ≃ₗ[k] Vec k m) (f : Vec k n ≃ₗ[k] Vec k n) (a : Vec k m) (y : Vec k n) :
    block e f (Fin.append a y)=Fin.append (e a) (f y) := by
  rw [block_apply,show front (n:=n) (Fin.append a y)=a from funext (Fin.append_left a y),
    show back (m:=m) (Fin.append a y)=y from funext (Fin.append_right a y)]

def transpose {m : ℕ} (e : Vec k m ≃ₗ[k] Vec k m) : Vec k m ≃ₗ[k] Vec k m :=
  { quotientFourierFrequency e.toLinearMap with
    invFun := quotientFourierFrequency e.symm.toLinearMap
    left_inv := quotientFourierFrequency_section _ _ e.apply_symm_apply
    right_inv := quotientFourierFrequency_section _ _ e.symm_apply_apply }

theorem transpose_dot {m : ℕ} (e : Vec k m ≃ₗ[k] Vec k m) (v w : Vec k m) :
    dot (transpose e v) w = dot v (e w) := quotientFourierFrequency_dot .. 

def outputsFrame (N : Vec k 2 ≃ₗ[k] Vec k 2) := block N (LinearEquiv.refl k (Vec k 1))
def headFrame (N : Vec k 2 ≃ₗ[k] Vec k 2) := transpose (outputsFrame N).symm
def tailFrame (N W : Vec k 2 ≃ₗ[k] Vec k 2) := block N (block (LinearEquiv.refl k (Vec k 1)) W)
def ambient (N W : Vec k 2 ≃ₗ[k] Vec k 2) := block (headFrame N) (tailFrame N W)

def pullForms (M : Mat k 2) (N : Vec k 2 ≃ₗ[k] Vec k 2) (p : Fin 2 → Poly k 2) : Fin 2 → Poly k 2 :=
  fun i ↦ ∑ j, C (M i j)*linearPullback N.toLinearMap (p j)

theorem pullForms_hom (M : Mat k 2) (N : Vec k 2 ≃ₗ[k] Vec k 2) (p : Fin 2 → Poly k 2) (d : ℕ)
    (hom : ∀ j,(p j).IsHomogeneous d) (i) : (pullForms M N p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun j _ ↦ (homogeneous_linearPullback _ (hom j)).C_mul _

theorem pullForms_val (M : Mat k 2) (N : Vec k 2 ≃ₗ[k] Vec k 2) (p : Fin 2 → Poly k 2) (t : Vec k 2) :
    (fun i ↦ eval t (pullForms M N p i))=M *ᵥ (fun j ↦ eval (N t) (p j)) := by
  funext i; simp [pullForms,mulVec,dotProduct,eval_linearPullback]

def movingOutput (N : Vec k 2 ≃ₗ[k] Vec k 2) (b : Fin 2 → Poly k 2) := pullForms N.symm.toLinearMap.toMatrix' N b

def baseForm (N : Vec k 2 ≃ₗ[k] Vec k 2) (H : Poly k 2) := linearPullback N.toLinearMap H

def gram (W : Vec k 2 ≃ₗ[k] Vec k 2) (M : Mat k 2) : Mat k 2 := W.toLinearMap.toMatrix'ᵀ*M*W.toLinearMap.toMatrix'

theorem gram_sym (W : Vec k 2 ≃ₗ[k] Vec k 2) (M : Mat k 2) (sym : M.IsSymm) : (gram W M).IsSymm := by
  simp [gram,Matrix.IsSymm,transpose_mul,sym.eq,Matrix.mul_assoc]

def pencil (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) : Pencil k 2 where
  M₀ := gram W (P.matrix (N ![1,0]))
  M₁ := gram W (P.matrix (N ![0,1]))
  sym₀ := gram_sym W _ ((P.sym₀.smul _).add (P.sym₁.smul _))
  sym₁ := gram_sym W _ ((P.sym₀.smul _).add (P.sym₁.smul _))
  b := pullForms W.toLinearMap.toMatrix'ᵀ N P.b
  bquad := pullForms_hom _ _ _ _ P.bquad
  C := baseForm N P.C
  cubic := homogeneous_linearPullback _ P.cubic

theorem pencil_matrix (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) (t : Vec k 2) :
    (pencil N W P).matrix t = gram W (P.matrix (N t)) := by
  have dec : t=t 0 • ![1,0]+t 1 • ![0,1] := by funext i; fin_cases i <;> simp
  have e : N t=t 0 • N ![1,0]+t 1 • N ![0,1] := (congrArg N dec).trans (by rw [map_add,map_smul,map_smul])
  rw [e]
  simp only [Pencil.matrix,pencil,gram,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add]
  abel

theorem gram_det (W : Vec k 2 ≃ₗ[k] Vec k 2) (M : Mat k 2) : (gram W M).det ≠ 0 ↔ M.det ≠ 0 := by
  have inj : Function.Injective (W.toLinearMap.toMatrix' *ᵥ ·) := fun x y h ↦ W.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using h)
  have nd := (isUnit_iff_ne_zero).mp ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj))
  simp only [gram,det_mul,det_transpose,mul_ne_zero_iff]
  exact ⟨fun h ↦ h.1.2,fun h ↦ ⟨⟨nd,h⟩,nd⟩⟩

def binary (y : Vec k 5) : Vec k 2 := ![y 3,y 4]

private theorem tail_read (N W : Vec k 2 ≃ₗ[k] Vec k 2) (y : Vec k 5) :
    normal (tailFrame N W y)=N (normal y) ∧ (tailFrame N W y) 2=y 2 ∧ binary (tailFrame N W y)=W (binary y) := by
  let p : Vec k 2 := front (n:=3) y
  let z : Vec k 3 := back (m:=2) y
  have pEq : p=normal y := by funext i; fin_cases i <;> rfl
  have zEq : back (m:=1) z=binary y := by funext i; fin_cases i <;> rfl
  let v := block (LinearEquiv.refl k (Vec k 1)) W z
  have tEq : tailFrame N W y=Fin.append (N p) v := rfl
  have vEq : v=Fin.append (front (n:=2) z) (W (binary y)) := by rw [←zEq]; rfl
  refine ⟨?_,?_,?_⟩
  · rw [tEq,←pEq]; funext i; fin_cases i
    · exact Fin.append_left (N p) v (0 : Fin 2)
    · exact Fin.append_left (N p) v (1 : Fin 2)
  · exact (Fin.append_right (N p) v (0 : Fin 3)).trans (by rw [vEq]; exact Fin.append_left _ _ (0 : Fin 1))
  · rw [tEq]; funext i; fin_cases i
    · exact (Fin.append_right (N p) v (1 : Fin 3)).trans (by rw [vEq]; exact Fin.append_right _ _ (0 : Fin 2))
    · exact (Fin.append_right (N p) v (2 : Fin 3)).trans (by rw [vEq]; exact Fin.append_right _ _ (1 : Fin 2))

theorem normal_tail (N W : Vec k 2 ≃ₗ[k] Vec k 2) (y : Vec k 5) : normal (tailFrame N W y)=N (normal y) :=
  (tail_read N W y).1

theorem onOpen_iff (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) (H : Poly k 2) (y : Vec k 5) :
    onOpen P H (tailFrame N W y) ↔ onOpen (pencil N W P) (baseForm N H) y := by
  simp only [onOpen,(tail_read N W y).1,(tail_read N W y).2.1,baseForm,eval_linearPullback,
    LinearEquiv.coe_toLinearMap,pencil_matrix,gram_det]

theorem output_val (N W : Vec k 2 ≃ₗ[k] Vec k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (y : Vec k 5) :
    output b H (tailFrame N W y) = outputsFrame N (output (movingOutput N b) (baseForm N H) y) := by
  let base (b : Fin 2 → Poly k 2) (y : Vec k 5) := y 2 • normal y+(fun i ↦ eval (normal y) (b i))
  have out (b : Fin 2 → Poly k 2) (H : Poly k 2) (y : Vec k 5) :
      output b H y=Fin.append (base b y) ![eval (normal y) H] := by
    funext i
    cases i using Fin.addCases (m:=2) (n:=1) with
    | left i => rw [Fin.append_left]; fin_cases i <;> simp [output,base,normal,mul_comm] <;> rfl
    | right i => rw [Fin.append_right]; fin_cases i; rfl
  rw [out,out,outputsFrame,block_append]
  congr 1
  · simp only [base,(tail_read N W y).2.1,normal_tail,movingOutput,pullForms_val,LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_toLinearMap,map_add,map_smul,N.apply_symm_apply]
  · simp only [normal_tail,baseForm,eval_linearPullback,LinearEquiv.refl_apply,LinearEquiv.coe_toLinearMap]

theorem remainder_val (N W : Vec k 2 ≃ₗ[k] Vec k 2) (P : Pencil k 2) (y : Vec k 5) :
    remainder P (tailFrame N W y)=remainder (pencil N W P) y := by
  let A := W.toLinearMap.toMatrix'
  let t := normal y
  let z := binary y
  have quadratic (M : Mat k 2) : quad (gram W M) z=quad M (W z) := by
    change z ⬝ᵥ (Aᵀ*M*A) *ᵥ z=(W z) ⬝ᵥ M *ᵥ W z
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,show A *ᵥ z=W z from W.toLinearMap.toMatrix'_mulVec z]
  have linear (w : Vec k 2) : dot (Aᵀ *ᵥ w) z=dot w (W z) := by
    rw [←show A *ᵥ z=W z from W.toLinearMap.toMatrix'_mulVec z]
    change (Aᵀ *ᵥ w) ⬝ᵥ z=w ⬝ᵥ (A *ᵥ z)
    rw [dotProduct_mulVec,←vecMul_transpose Aᵀ w,transpose_transpose]
  change quad (P.matrix _) (binary (tailFrame N W y))+dot _ (binary (tailFrame N W y))+_=_
  simp only [remainder,(tail_read N W y).2.2,normal_tail,pencil_matrix]
  change quad (P.matrix (N t)) (W z)+dot _ (W z)+eval (N t) P.C=quad (gram W (P.matrix (N t))) z+
    dot (fun i ↦ eval t (pullForms Aᵀ N P.b i)) z+eval t (baseForm N P.C)
  rw [quadratic,pullForms_val,linear,baseForm,eval_linearPullback]
  rfl

theorem model (N W : Vec k 2 ≃ₗ[k] Vec k 2) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (given : ∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) (a : Vec k 3) (y : Vec k 5) :
    eval (Fin.append a y) (linearPullback (ambient N W).toLinearMap F)=
      dot a (output (movingOutput N b) (baseForm N H) y)+remainder (pencil N W P) y := by
  rw [eval_linearPullback]
  change eval (block _ _ (Fin.append a y)) F=_
  rw [block_append,given,headFrame,transpose_dot,output_val,remainder_val,LinearEquiv.symm_apply_apply]

end DimensionGrowth.MovingEightRayFrame
