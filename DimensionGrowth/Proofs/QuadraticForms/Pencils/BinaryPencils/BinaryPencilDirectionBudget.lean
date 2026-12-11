/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilVectorRay
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilVectorRay
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic

/-! With the displacement as the second source axis the remaining
projective directions have a single affine parameter. The Wronskian
of the two outputs, the target frequency and the scalar twist each
exclude at most two of those rational directions. -/

@[expose] public noncomputable section
open Matrix Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def binaryPencilSpans (A B P : Vec k 2) : Prop :=
  binaryPencilWedge A B≠0 ∨ binaryPencilWedge A P≠0 ∨ binaryPencilWedge B P≠0

def binaryPencilDirection (A B P : Vec k 2) (t : k) := A+t • B+t^2 • P

def binaryPencilDirectionPolar (B P : Vec k 2) (t : k) := B+(2*t) • P

private def wedgeForm (v : Vec k 2) : Vec k 2 →ₗ[k] k where
  toFun x := binaryPencilWedge x v
  map_add' x y := by simp [binaryPencilWedge]; ring
  map_smul' s x := by simp [binaryPencilWedge]; ring

private theorem wedgeForm_nonzero (v : Vec k 2) (nv : v≠0) : wedgeForm v≠0 := by
  intro z
  have x := congrArg (fun f : Vec k 2 →ₗ[k] k ↦ f ![1,0]) z
  have y := congrArg (fun f : Vec k 2 →ₗ[k] k ↦ f ![0,1]) z
  apply nv
  funext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · simpa [wedgeForm,binaryPencilWedge] using y
  · simpa [wedgeForm,binaryPencilWedge] using x

private theorem detects (A B P : Vec k 2) (span : binaryPencilSpans A B P) (f : Vec k 2 →ₗ[k] k)
    (nf : f≠0) : f A≠0 ∨ f B≠0 ∨ f P≠0 := by
  by_contra! z
  have kill (U V : Vec k 2) (delta : binaryPencilWedge U V≠0) (hU : f U=0) (hV : f V=0) : f=0 := by
    apply LinearMap.ext
    intro x
    change f x=0
    conv_lhs => rw [←basisExpand U V x delta]
    simp [hU,hV]
  exact nf (span.elim (fun h ↦ kill A B h z.1 z.2.1)
    (Or.elim · (fun h ↦ kill A P h z.1 z.2.2) (fun h ↦ kill B P h z.2.1 z.2.2)))

private theorem directionWronskian (A B P : Vec k 2) (t : k) :
    binaryPencilWedge (binaryPencilDirection A B P t) (binaryPencilDirectionPolar B P t)=
      binaryPencilWedge A B+(2*binaryPencilWedge A P)*t+binaryPencilWedge B P*t^2 := by
  simp [binaryPencilWedge,binaryPencilDirection,binaryPencilDirectionPolar]
  ring

private theorem directionValue (A B P : Vec k 2) (t : k) (f : Vec k 2 →ₗ[k] k) :
    f (binaryPencilDirection A B P t)=f A+f B*t+f P*t^2 := by
  simp [binaryPencilDirection]
  ring

private theorem quadraticDirectionRoots [Fintype k] (a b c : k) (nz : a≠0 ∨ b≠0 ∨ c≠0) :
    (Finset.univ.filter (fun t : k ↦ a+b*t+c*t^2=0)).card≤2 := by
  let F : Polynomial k := C a+C b*X+C c*X^2
  have proper : F≠0 := by
    intro zero
    have eq (i : ℕ) := congrArg (fun T : Polynomial k ↦ T.coeff i) zero
    rcases nz with h|h|h
    · exact h (by simpa [F,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using eq 0)
    · exact h (by simpa [F,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using eq 1)
    · exact h (by simpa [F,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using eq 2)
  apply (card_le_degree_of_subset_roots (p:=F) (fun s hs ↦ (mem_roots proper).mpr ?_)).trans
  · dsimp [F]; compute_degree
  · simpa [IsRoot,F] using (Finset.mem_filter.mp hs).2

/-- The number of bad affine rays is at most six, uniformly in the
field, the base-point-free pencil, the nonzero output and the twist. -/
theorem binaryPencil_directionBudget [Fintype k] [NeZero (2:k)] (A B P M c : Vec k 2)
    (span : binaryPencilSpans A B P) (nm : M≠0) (nc : c≠0) :
    ∃ bad : Finset k,bad.card≤6 ∧ ∀ t∉bad,
      binaryPencilWedge (binaryPencilDirection A B P t) (binaryPencilDirectionPolar B P t)≠0 ∧
      binaryPencilWedge (binaryPencilDirection A B P t) M≠0 ∧ dot c (binaryPencilDirection A B P t)≠0 := by
  let W := Finset.univ.filter fun t ↦
    binaryPencilWedge (binaryPencilDirection A B P t) (binaryPencilDirectionPolar B P t)=0
  let m := wedgeForm M
  let l := (dotProductEquiv k (Fin 2)) c
  let cut (f : Vec k 2 →ₗ[k] k) := Finset.univ.filter fun t ↦ f (binaryPencilDirection A B P t)=0
  have small (f : Vec k 2 →ₗ[k] k) (nf : f≠0) : (cut f).card≤2 := by
    simpa only [cut,directionValue] using quadraticDirectionRoots _ _ _ (detects A B P span f nf)
  have ws : W.card≤2 := by
    have non : binaryPencilWedge A B≠0 ∨ 2*binaryPencilWedge A P≠0 ∨ binaryPencilWedge B P≠0 :=
      span.imp_right (Or.imp_left (mul_ne_zero (NeZero.ne _)))
    simpa only [W,directionWronskian] using quadraticDirectionRoots _ _ _ non
  have ms := small m (wedgeForm_nonzero M nm)
  have cs := small l ((dotProductEquiv k (Fin 2)).map_ne_zero_iff.mpr nc)
  refine ⟨W∪cut m∪cut l,?_,?_⟩
  · have := Finset.card_union_le W (cut m)
    have := Finset.card_union_le (W∪cut m) (cut l)
    omega
  · intro t ht
    simpa [W,cut,m,l,wedgeForm,dot] using ht

/-- At any affine ray with nonzero first value, at least one of its
two determinant coefficients is nonzero. Even a bad ray therefore
has at most one singular scalar system. -/
theorem binaryPencil_directionTransverse (A B P : Vec k 2) (span : binaryPencilSpans A B P) (t : k)
    (nonzero : binaryPencilDirection A B P t≠0) :
    binaryPencilWedge (binaryPencilDirection A B P t) (binaryPencilDirectionPolar B P t)≠0 ∨
      binaryPencilWedge (binaryPencilDirection A B P t) P≠0 := by
  let U := binaryPencilDirection A B P t
  let V := binaryPencilDirectionPolar B P t
  let f := wedgeForm U
  have law (y : Vec k 2) : f y= -binaryPencilWedge U y := by change binaryPencilWedge y U=_; unfold binaryPencilWedge; ring
  by_contra! bad
  have v : f V=0 := by rw [law,bad.1,neg_zero]
  have p : f P=0 := by rw [law,bad.2,neg_zero]
  have b : f B=0 := by simpa [V,binaryPencilDirectionPolar,p] using v
  have z : f U=0 := by change U 0*U 1-U 1*U 0=0; ring
  have a : f A=0 := by simpa [U,binaryPencilDirection,b,p] using z
  rcases detects A B P span f (wedgeForm_nonzero U nonzero) with ar|br|pr
  · exact ar a
  · exact br b
  · exact pr p

end DimensionGrowth
