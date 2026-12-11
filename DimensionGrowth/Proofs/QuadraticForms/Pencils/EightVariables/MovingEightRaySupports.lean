/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightFreeRayRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentreSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentreSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.Tactic

/-! Uniform equations for the three singular-ray supports. For a nonzero
compatibility vector its nonzero pivot gives six explicit minor equations.
All coordinates are the original sixteen displacement-frequency parameters. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightRaySupports
open MovingEightSingularDirection MovingEightFreeRay
open MovingEightZeroCentre (weights weights_homogeneous)
variable {k : Type} [Field k]

private def select {R : Type} [Zero R] (rad : Bool) (v : Fin 8 → R) : Fin 3 → R :=
  ![v 1,v 2,if rad then v 7 else 0]

private def frequency (rad : Bool) : Fin 3 → Poly k 16 := select rad (fun i ↦ X (i.natAdd 8))
private def shift (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Fin 3 → Poly k 16 :=
  select rad (fun i ↦ rename (Fin.castAdd 8) (weights P b H i))

private theorem freq_at (rad : Bool) (z : Vec k 16) (i : Fin 3) :
    eval z (frequency (k:=k) rad i)=project rad (back (m:=8) z) i := by
  fin_cases i <;> cases rad <;> simp [frequency,select,project,back]

private theorem shift_at (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 16) (i : Fin 3) :
    eval z (shift rad P b H i)=displacement rad P b H (front (n:=8) z) i := by
  fin_cases i <;> cases rad <;> simp [shift,select,displacement,project,eval_rename,Function.comp_def] <;> rfl

private theorem freq_degree (rad : Bool) (i : Fin 3) : (frequency (k:=k) rad i).totalDegree≤2 := by
  fin_cases i <;> cases rad <;> simp [frequency,select]

private theorem shift_degree (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (i : Fin 3) : (shift rad P b H i).totalDegree≤2 := by
  have deg (j : Fin 8) := (totalDegree_rename_le (Fin.castAdd 8) (weights P b H j)).trans
    (weights_homogeneous P b H hb hH j).totalDegree_le
  fin_cases i <;> cases rad <;> first | exact deg _ | simp [shift,select]

private theorem equations {A D : Fin 3 → Poly k 16} (dA : ∀ i,(A i).totalDegree≤2) (dD : ∀ i,(D i).totalDegree≤2)
    (openCut : Bool) : complexity {z : Vec k 16 | (∀ i,eval z (A i)=0) ∧ (∀ i,eval z (D i)=0) ∧
      (openCut=true → z 4≠0)} 24 := by
  let F : Chart k 16 := ⟨List.ofFn A ++ List.ofFn D,if openCut then [X 4] else []⟩
  have bd : F.bounded 7 := by
    cases openCut <;> simp [F,Chart.bounded] <;> grind
  have eq : F.carrier={z : Vec k 16 | (∀ i,eval z (A i)=0) ∧ (∀ i,eval z (D i)=0) ∧
      (openCut=true → z 4≠0)} := by
    ext z; cases openCut <;> simp [F,Chart.carrier,Fin.forall_fin_succ] <;> tauto
  rw [←eq]; exact Chart.complexity_carrier bd

theorem joint_complexity (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) :
    complexity (MovingEightFreeRay.joint rad P b H) 24 := by
  have cap := equations (freq_degree (k:=k) rad) (shift_degree rad P b H hb hH) true
  convert cap using 1
  ext z
  simp only [MovingEightFreeRay.joint,Set.mem_ofPred_eq,freq_at,shift_at,true_implies,funext_iff,Pi.zero_apply]
  tauto

private theorem line_iff (K v : Vec k 3) (j : Fin 3) (nz : K j≠0) :
    (∃ a : k,v=a • K) ↔ ∀ i, K j*v i-K i*v j=0 := by
  constructor
  · rintro ⟨a,rfl⟩ i
    simp only [Pi.smul_apply,smul_eq_mul]; ring
  · intro all
    refine ⟨v j/K j,?_⟩; funext i
    change v i=v j/K j*K i
    field_simp [nz]
    linear_combination all i

theorem exceptional_complexity (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (nz : ray rad P b H≠0) :
    complexity (exceptional rad P b H) 24 := by
  let K := ray rad P b H
  obtain ⟨j,nj⟩ : ∃ j,K j≠0 := by by_contra! all; exact nz (funext all)
  let minors (A : Fin 3 → Poly k 16) (i : Fin 3) := C (K j)*A i-C (K i)*A j
  have deg (A : Fin 3 → Poly k 16) (d : ∀ i,(A i).totalDegree≤2) (i) : (minors A i).totalDegree≤2 := by
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    all_goals exact (totalDegree_mul ..).trans (by simp [d])
  have cap := equations (deg _ (freq_degree (k:=k) rad)) (deg _ (shift_degree rad P b H hb hH)) false
  convert cap using 1
  ext z
  simp only [exceptional,Set.mem_ofPred_eq,minors,map_sub,map_mul,eval_C,freq_at,shift_at,
    Bool.false_eq_true,false_implies,and_true]
  exact and_congr (line_iff K _ j nj) (line_iff K _ j nj)

private theorem flat_complexity (J : Mat k 2) (P : Pencil k 2) (b : Fin 2 → Poly k 2) :
    complexity {z : Vec k 16 | flatTests J P b (back (m:=8) z)} 19 := by
  let B := pencilTwist P
  let row (i : Fin 2) : Poly k 16 := C (J i 0)*X 14+C (J i 1)*X 15
  let line : Poly k 16 := X 11-C (eval ![1,0] (b 0))*X 13-C ((2:k)⁻¹)*(C (B 0)*row 0+C (B 1)*row 1)
  let inv : Poly k 16 := -(X 13*X 8)-C ((4:k)⁻¹)*(X 14*row 0+X 15*row 1)
  have linear (i) : (row i).IsHomogeneous 1 := ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _)
  have hl : line.IsHomogeneous 1 := ((isHomogeneous_X k 11).sub ((isHomogeneous_X k _).C_mul _)).sub
    ((((linear 0).C_mul _).add ((linear 1).C_mul _)).C_mul _)
  have hi : inv.IsHomogeneous 2 := (((isHomogeneous_X k 13).mul (isHomogeneous_X k 8)).neg).sub
    ((((isHomogeneous_X k _).mul (linear 0)).add ((isHomogeneous_X k _).mul (linear 1))).C_mul _)
  let U : Chart k 16 := ⟨[line,inv],[]⟩
  have bd : U.bounded 2 := by simp [U,Chart.bounded,hl.totalDegree_le.trans (by decide : 1≤2),hi.totalDegree_le]
  have eq : U.carrier={z : Vec k 16 | flatTests J P b (back (m:=8) z)} := by
    ext z
    simp only [U,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_cons,List.not_mem_nil,false_implies,
      forall_const,and_true,line,inv,row,map_sub,map_neg,map_mul,map_add,eval_X,eval_C,flatTests,dot,quad,
      xFrequency,back,mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    simp only [show Fin.natAdd 8 (0 : Fin 8)=(8 : Fin 16) from rfl,
      show Fin.natAdd 8 (3 : Fin 8)=(11 : Fin 16) from rfl,
      show Fin.natAdd 8 (5 : Fin 8)=(13 : Fin 16) from rfl,
      show Fin.natAdd 8 (6 : Fin 8)=(14 : Fin 16) from rfl,
      show Fin.natAdd 8 (7 : Fin 8)=(15 : Fin 16) from rfl,B]
    apply and_congr <;> apply Iff.of_eq <;> congr 1 <;> ring
  rw [←eq]; exact Chart.complexity_carrier bd

theorem deep_complexity (J : Mat k 2) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) :
    complexity (deep J P b H) 499 := (joint_complexity false P b H hb hH).inter (flat_complexity J P b)

end DimensionGrowth.MovingEightRaySupports
