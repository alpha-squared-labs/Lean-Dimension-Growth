/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilGoodRay
import Mathlib.Tactic

/-! Coordinate-free extraction of the good-ray estimate. The output
basis consists of the quadratic value and its first polar in the
direction of the displacement, both defined over the ground field. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def binaryPencilWedge (U V : Vec k 2) : k := U 0*V 1-U 1*V 0

def binaryPencilRayValue (U V P : Vec k 2) (s : k) : Vec k 2 :=
  s^2 • U+s • V+P

/-- The original output-vector equation in a nonzero source ray. -/
def binaryPencilVectorRayTerm (ψ : AddChar k ℂ) (U V P M c : Vec k 2) (w s b r : k) : ℂ :=
  if s≠0 ∧ b*r*(b+r)≠0 ∧ b • (s^2 • U)+r • binaryPencilRayValue U V P s=M then
    ψ (r*dot c (binaryPencilRayValue U V P s)+w*s) else 0

private theorem wedge_left (U V Z : Vec k 2) (a b : k) :
    binaryPencilWedge (a • U+b • V) Z=a*binaryPencilWedge U Z+b*binaryPencilWedge V Z := by
  simp [binaryPencilWedge]
  ring

private theorem basisExpand (U V Z : Vec k 2) (delta : binaryPencilWedge U V≠0) :
    (binaryPencilWedge Z V/binaryPencilWedge U V) • U+
      (binaryPencilWedge U Z/binaryPencilWedge U V) • V=Z := by
  funext i
  have component (j : Fin 2) : (binaryPencilWedge Z V/binaryPencilWedge U V)*U j+
      (binaryPencilWedge U Z/binaryPencilWedge U V)*V j=Z j := by
    field_simp
    unfold binaryPencilWedge
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> ring
  exact component i

private theorem basisEq (U V : Vec k 2) (delta : binaryPencilWedge U V≠0) (a b c d : k) :
    a • U+b • V=c • U+d • V ↔ a=c ∧ b=d := by
  constructor
  · intro eq
    have first := congrArg (fun z ↦ binaryPencilWedge z V) eq
    have second := congrArg (fun z ↦ binaryPencilWedge z U) eq
    rw [wedge_left,wedge_left,show binaryPencilWedge V V=0 by simp [binaryPencilWedge,mul_comm],mul_zero,add_zero,mul_zero,add_zero] at first
    rw [wedge_left,wedge_left,show binaryPencilWedge U U=0 by simp [binaryPencilWedge,mul_comm],mul_zero,zero_add,mul_zero,zero_add] at second
    have rev : binaryPencilWedge V U= -binaryPencilWedge U V := by unfold binaryPencilWedge; ring
    exact ⟨mul_right_cancel₀ delta first,mul_right_cancel₀ (rev.trans_ne (neg_ne_zero.mpr delta)) second⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Independent output and polar, transverse output frequency and a
nonzero first phase coefficient give square-root cancellation on the
actual scalar ray. No splitting assumption is made on the pencil. -/
theorem binaryPencil_vectorGoodRay [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (U V P M c : Vec k 2) (w : k) (delta : binaryPencilWedge U V≠0)
    (freq : binaryPencilWedge U M≠0) (twist : dot c U≠0)
    (free : ∀ s,binaryPencilRayValue U V P s≠0) :
    ‖∑ s : k,∑ b : k,∑ r : k,binaryPencilVectorRayTerm ψ U V P M c w s b r‖≤
      2*Real.sqrt (residueSize k)+4 := by
  let D := binaryPencilWedge U V
  let h := binaryPencilWedge P V/D
  let e := binaryPencilWedge U P/D
  let m := binaryPencilWedge M V/D
  let a := binaryPencilWedge U M/D
  have na : a≠0 := div_ne_zero freq delta
  have base (s : k) : binaryPencilRayValue U V P s=(s^2+h) • U+(s+e) • V := by
    change s^2 • U+s • V+P=_
    conv_lhs => rw [←basisExpand U V P delta]
    rw [add_smul,add_smul]
    abel
  have co (s b r : k) : (b • (s^2 • U)+r • binaryPencilRayValue U V P s=M) ↔
      b*s^2+r*(s^2+h)=m ∧ r*(s+e)=a := by
    rw [base,smul_add,smul_smul,smul_smul,smul_smul,←add_assoc,←add_smul]
    conv_lhs => rhs; rw [←basisExpand U V M delta]
    exact basisEq U V delta _ _ m a
  have phase (s : k) : dot c (binaryPencilRayValue U V P s)=dot c U*(s^2+h)+dot c V*(s+e) := by
    rw [base]
    change c ⬝ᵥ _=_
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    change (s^2+h)*dot c U+(s+e)*dot c V=_
    ring
  have point (s b r : k) :
      binaryPencilVectorRayTerm ψ U V P M c w s b r=binaryPencilRayTerm ψ 0 h 1 e m a (dot c U) (dot c V) w s b r := by
    simp only [binaryPencilVectorRayTerm,binaryPencilRayTerm,co,phase,zero_mul,one_mul,add_zero]
  have pole : (-(e: k)/1)^2+0*(-e/1)+h≠0 := by
    simpa only [div_one,zero_mul,add_zero] using (show (-e)^2+h≠0 from fun eq ↦ free (-e)
      (by rw [base,eq,zero_smul,neg_add_cancel,zero_smul,zero_add]))
  simp_rw [point]
  exact binaryPencil_goodRay_bound ψ nt odd 0 h 1 e m a _ _ w one_ne_zero na twist pole

end DimensionGrowth
