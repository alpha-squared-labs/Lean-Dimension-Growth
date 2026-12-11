/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilPlaneSum
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilVectorRay
import Mathlib.Tactic

/-! The binary pencil (X²+κY²,XY) with arbitrary nonzero displacement.
The input and output directions and all changes of variables are
defined over the field of summation, for every κ different from zero. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def binaryDiagonalValue (κ : k) (x : Vec k 2) : Vec k 2 := ![x 0^2+κ*x 1^2,x 0*x 1]

private def binaryDiagonalPolar (κ : k) (x y : Vec k 2) : Vec k 2 :=
  ![2*x 0*y 0+2*κ*x 1*y 1,x 0*y 1+x 1*y 0]

private theorem diagonalFree (κ : k) (nk : κ≠0) (z : Vec k 2) (nz : z≠0) : binaryDiagonalValue κ z≠0 := by
  intro zero
  have f : z 0^2+κ*z 1^2=0 := congrFun zero 0
  have g : z 0*z 1=0 := congrFun zero 1
  have both : z 0=0 ∧ z 1=0 := by
    rcases mul_eq_zero.mp g with h|h
    · exact ⟨h,by simpa [h,nk] using f⟩
    · exact ⟨by simpa [h] using f,h⟩
  exact nz (funext fun i ↦ by rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> tauto)

private theorem wedge_values (A B P : Vec k 2) (s t x y : k) :
    binaryPencilWedge (binaryPencilValue A B P s t) (binaryPencilValue A B P x y)=
      (s^2*x*y-s*t*x^2)*binaryPencilWedge A B+(s^2*y^2-t^2*x^2)*binaryPencilWedge A P+
        (s*t*y^2-t^2*x*y)*binaryPencilWedge B P := by
  simp [binaryPencilValue,binaryPencilWedge]
  ring

private theorem directionBasis (p : Vec k 2) (np : p≠0) :
    ∃ (e : Vec k 2) (R : (k × k) ≃ Vec k 2),∀ s t : k,R (s,t)=s • e+t • p := by
  obtain ⟨e,de⟩ : ∃ e : Vec k 2,binaryPencilWedge e p≠0 := by
    by_cases n₀ : p 0=0
    · have n₁ : p 1≠0 := fun z ↦ np (funext fun i ↦ by fin_cases i <;> simp [z,n₀])
      exact ⟨![1,0],by simpa [binaryPencilWedge] using n₁⟩
    exact ⟨![0,1],by simpa [binaryPencilWedge] using n₀⟩
  let f (z : k×k) := z.1 • e+z.2 • p
  have inj : Function.Injective f := fun x y h ↦ Prod.ext ((basisEq e p de ..).mp h).1 ((basisEq e p de ..).mp h).2
  have sur : Function.Surjective f := fun z ↦ ⟨(_, _),basisExpand e p z de⟩
  exact ⟨e,Equiv.ofBijective f ⟨inj,sur⟩,fun _ _ ↦ rfl⟩

/-- The signed frequency convention is bQ(x)+rQ(x+p)=-v. -/
def binaryDiagonalScalarSum [Fintype k] (ψ : AddChar k ℂ) (κ : k) (c p v w : Vec k 2) : ℂ :=
  ∑ x : Vec k 2,∑ b : k,∑ r : k,if b*r*(b+r)≠0 ∧ b • binaryDiagonalValue κ x+r • binaryDiagonalValue κ (x+p)= -v
    then ψ (r*dot c (binaryDiagonalValue κ (x+p))+dot w x) else 0

/-- The bound for a rational binary plane in any displacement frame.
The sole radial condition is tested on the actual displacement. -/
theorem binaryDiagonal_scalarBound [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (κ : k) (nk : κ≠0) (c p v w : Vec k 2) (np : p≠0) (nv : v≠0) (nc : c≠0)
    (radial : ∀ a : k,v=a • binaryDiagonalValue κ p → dot c (binaryDiagonalValue κ p)≠0 ∨ dot w p≠0) :
    ‖binaryDiagonalScalarSum ψ κ c p v w‖≤residueSize k*(2*Real.sqrt (residueSize k)+26) := by
  obtain ⟨e,R,coord⟩ := directionBasis p np
  let A := binaryDiagonalValue κ e
  let B := binaryDiagonalPolar κ e p
  let P := binaryDiagonalValue κ p
  have quad (s t : k) : binaryPencilValue A B P s t=binaryDiagonalValue κ (R (s,t)) := by
    rw [coord]
    funext i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [binaryPencilValue,A,B,P,binaryDiagonalValue,binaryDiagonalPolar] <;> ring
  have span : binaryPencilSpans A B P := by
    by_contra z
    change ¬(_ ∨ _ ∨ _) at z
    push Not at z
    obtain ⟨⟨s,t⟩,r₁⟩ := R.surjective (![1,0] : Vec k 2)
    obtain ⟨⟨x,y⟩,r₂⟩ := R.surjective (![1,1] : Vec k 2)
    have eq := wedge_values A B P s t x y
    rw [z.1,z.2.1,z.2.2,quad,quad,r₁,r₂] at eq
    simp [binaryDiagonalValue,binaryPencilWedge] at eq
  have free (s t : k) (nonzero : s≠0 ∨ t≠0) : binaryPencilValue A B P s t≠0 := by
    rw [quad]
    apply diagonalFree κ nk
    intro zero
    have r₀ : R (0,0)=0 := by simp [coord]
    have both := R.injective (zero.trans r₀.symm)
    exact nonzero.elim (· (congrArg Prod.fst both)) (· (congrArg Prod.snd both))
  have shift (s t : k) : R (s,t+1)=R (s,t)+p := by rw [coord,coord,add_smul,one_smul,add_assoc]
  have linear (s t : k) : dot w (R (s,t))=dot w e*s+dot w p*t := by
    rw [coord]
    change w ⬝ᵥ _=_
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    change s*dot w e+t*dot w p=_
    ring
  have sum : binaryDiagonalScalarSum ψ κ c p v w=binaryPencilPlaneSum ψ A B P (-v) c (dot w e) (dot w p) := by
    rw [binaryDiagonalScalarSum,←Equiv.sum_comp R,Fintype.sum_prod_type]
    simp only [binaryPencilPlaneSum,binaryPencilPointTerm,quad,shift,linear]
  rw [sum]
  apply binaryPencil_planeBound ψ nt odd A B P _ c _ _ span free (neg_ne_zero.mpr nv) nc
  intro a h
  exact radial (-a) (by rw [neg_smul,←h,neg_neg])

end DimensionGrowth
