/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisTopSpan
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters

/-! The actual scalar and endpoint coordinates of the critical
three-dimensional fibre with one shared binary factor. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

def segreRulingTensor (swap : Bool) (P Y : Vec k 2) : Vec k 4 := segreFourValues (segreAxisBlocks swap P Y)

def segreRulingDet (V Y : Vec k 2) : k := V 0*Y 1-V 1*Y 0

private def rulingEntry (swap : Bool) (i j : Fin 2) : Fin 4 :=
  if swap then ![![0,2],![1,3]] i j else ![![0,1],![2,3]] i j

private theorem rulingEntry_value (swap : Bool) (P Y : Vec k 2) (i j : Fin 2) :
    segreRulingTensor swap P Y (rulingEntry swap i j)=P i*Y j := by
  cases swap <;> fin_cases i <;> fin_cases j <;> simp [segreRulingTensor,segreAxisBlocks,rulingEntry,segreFourValues,mul_comm]

private theorem rulingBasis_coord (V Y : Vec k 2) (ind : segreRulingDet V Y≠0) (y : Vec k 2) :
    ∃ d t : k,y=d • V+t • Y := by
  refine ⟨(y 0*Y 1-y 1*Y 0)/segreRulingDet V Y,(V 0*y 1-V 1*y 0)/segreRulingDet V Y,?_⟩
  funext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [ind] <;> dsimp [segreRulingDet] <;> ring

private theorem rulingBasis_zero (V Y : Vec k 2) (ind : segreRulingDet V Y≠0) {a b : k}
    (eq : a • V+b • Y=0) : a=0 ∧ b=0 := by
  have eqn (i : Fin 2) : a*V i+b*Y i=0 := congrFun eq i
  constructor
  · apply (mul_eq_zero.mp (show a*segreRulingDet V Y=0 from ?_)).resolve_right ind
    dsimp [segreRulingDet]
    linear_combination (Y 1)*eqn 0-(Y 0)*eqn 1
  · apply (mul_eq_zero.mp (show b*segreRulingDet V Y=0 from ?_)).resolve_right ind
    dsimp [segreRulingDet]
    linear_combination (V 0)*eqn 1-(V 1)*eqn 0

private theorem rulingBlocks_add (s : Bool) (X y P Y : Vec k 2) :
    segreAxisBlocks s X y+segreAxisBlocks s P Y=segreAxisBlocks s (X+P) (y+Y) := by
  cases s <;> funext i <;> fin_cases i <;> rfl

def segreRulingParam (s : Bool) (P Y V : Vec k 2) (l d t : k) : Vec k (4+2) :=
  Fin.append (segreAxisBlocks s (l • P) (d • V+t • Y)) ![-(1+t)/(l*d),t/((l+1)*d)]

/-- A point of the original double-endpoint fibre determines the common
factor coordinate λ and the two coordinates (d,t) of its other factor.
It has λd(λ+1)≠0 and the displayed original scalar pair. -/
theorem segreRuling_endpoint_parameters (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0) {z : Vec k (4+2)}
    (hz : z∈twoEndpointFiber M (segreAxisBlocks s P Y) (segreRulingTensor s P V)) :
    ∃ l d t : k,l≠0 ∧ l+1≠0 ∧ d≠0 ∧ z=segreRulingParam s P Y V l d t := by
  let T : Vec k 4 := front (n:=2) z
  let b := back (m:=4) z 0
  let r := back (m:=4) z 1
  have sum : b+r≠0 := right_ne_zero_of_mul hz.1
  obtain ⟨X,y,form⟩ : ∃ X y : Vec k 2,T=segreAxisBlocks s X y := by
    cases s
    · exact ⟨![T 0,T 1],![T 2,T 3],funext fun i ↦ by fin_cases i <;> rfl⟩
    · exact ⟨![T 2,T 3],![T 0,T 1],funext fun i ↦ by fin_cases i <;> rfl⟩
  obtain ⟨d,t,yEq⟩ := rulingBasis_coord V Y ind y
  obtain ⟨a,na⟩ := Function.ne_iff.mp np
  change P a≠0 at na
  have coord (i : Fin 2) : d*(b*X i+r*(X i+P i))+P i=0 ∧ t*(b*X i+r*(X i+P i))+r*(X i+P i)=0 := by
    apply rulingBasis_zero V Y ind
    funext j
    have h := congrFun hz.2.2.2 (rulingEntry s i j)
    change b*M.mapValue T _+r*M.mapValue (T+segreAxisBlocks s P Y) _= -segreRulingTensor s P V _ at h
    rw [form,rulingBlocks_add,tensor,tensor] at h
    change b*segreRulingTensor s X y _+r*segreRulingTensor s (X+P) (y+Y) _= -segreRulingTensor s P V _ at h
    rw [rulingEntry_value,rulingEntry_value,rulingEntry_value,Pi.add_apply,Pi.add_apply,congrFun yEq j] at h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
    linear_combination h
  have nd : d≠0 := fun n ↦ na (by simpa [n] using (coord a).1)
  let l := (-1/d-r)/(b+r)
  have xEq : X=l • P := by
    funext i
    change X i=((-1/d-r)/(b+r))*P i
    field_simp [nd,sum]
    linear_combination (coord i).1
  have next : X+P=(l+1) • P := by rw [xEq,add_smul,one_smul]
  have l0 : l≠0 := by
    intro h
    apply hz.2.1
    rw [show front (n:=2) z=T from rfl,form,tensor]
    exact (segreAxis_output_zero ..).mpr (Or.inl (by rw [xEq,h,zero_smul]))
  have l1 : l+1≠0 := by
    intro h
    apply hz.2.2.1
    rw [show front (n:=2) z=T from rfl,form,rulingBlocks_add,tensor]
    exact (segreAxis_output_zero ..).mpr (Or.inl (by rw [next,h,zero_smul]))
  have A : d*(b*l+r*(l+1))+1=0 := by
    apply (mul_eq_zero.mp (show (d*(b*l+r*(l+1))+1)*P a=0 from ?_)).resolve_right na
    have h := (coord a).1
    rw [xEq] at h
    simp only [Pi.smul_apply,smul_eq_mul] at h
    linear_combination h
  have B : t*(b*l+r*(l+1))+r*(l+1)=0 := by
    apply (mul_eq_zero.mp (show (t*(b*l+r*(l+1))+r*(l+1))*P a=0 from ?_)).resolve_right na
    have h := (coord a).2
    rw [xEq] at h
    simp only [Pi.smul_apply,smul_eq_mul] at h
    linear_combination h
  have right : d*(r*(l+1))=t := by linear_combination d*B-t*A
  have left : b*(l*d)= -(1+t) := by linear_combination A-right
  have br : (back (m:=4) z : Vec k 2)=![-(1+t)/(l*d),t/((l+1)*d)] := by
    funext i
    fin_cases i
    · exact (eq_div_iff (mul_ne_zero l0 nd)).mpr left
    · change r=t/((l+1)*d)
      exact (eq_div_iff (mul_ne_zero l1 nd)).mpr ((by ring : r*((l+1)*d)=d*(r*(l+1))).trans right)
  refine ⟨l,d,t,l0,l1,nd,?_⟩
  rw [←Fin.append_castAdd_natAdd (m:=4) (n:=2) (f:=z)]
  exact congrArg₂ Fin.append ((form.trans (congrArg₂ (segreAxisBlocks s) xEq yEq))) br

end DimensionGrowth
