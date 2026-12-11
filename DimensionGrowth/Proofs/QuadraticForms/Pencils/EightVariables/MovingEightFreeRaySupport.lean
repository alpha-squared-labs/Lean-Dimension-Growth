/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightFreeRayRankTwo
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import Mathlib.Tactic

/-! Geometric support of the free-U ray in the original sixteen joint
coordinates. Along each of the finitely many possible normal slopes the
shift p and the longitudinal displacement are polynomial in p₂. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightFreeRay
open MovingEightSingularDirection
open MovingEightZeroCentre (weights)
variable {k : Type} [Field k]

def joint (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Set (Vec k 16) :=
  {z | let h := front (n:=8) z
       h 4 ≠ 0 ∧ project rad (back (m:=8) z)=0 ∧ displacement rad P b H h=0}

def deep (J : Mat k 2) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Set (Vec k 16) :=
  {z | z ∈ joint false P b H ∧ flatTests J P b (back (m:=8) z)}

theorem shiftOnSlope (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : (b 1).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (h : Vec k 8)
    (np : h 4 ≠ 0) (zero : displacement rad P b H h=0) :
    ∃ a : k, eval ![a,1] H=0 ∧ h 3=a*h 4 ∧ h 5= -(h 4)*eval ![a,1] (b 1) := by
  let a := h 3/h 4
  have p₁ : h 3=a*h 4 := (div_mul_cancel₀ _ np).symm
  have normal : (![h 3,h 4] : Vec k 2)=h 4 • ![a,1] := by funext i; fin_cases i <;> simp [p₁,mul_comm]
  have coords : h ∘ (![3,4] : Fin 2 → Fin 8)=![h 3,h 4] := by funext i; fin_cases i <;> rfl
  have w : eval h (weights P b H 1)=0 := congrFun zero 0
  have y : eval h (weights P b H 2)=0 := congrFun zero 1
  simp [weights,eval_rename,coords] at w y
  change h 4*h 5+eval ![h 3,h 4] (b 1)=0 at w
  change eval ![h 3,h 4] H=0 at y
  rw [normal,hb.eval_smul] at w
  rw [normal,hH.eval_smul] at y
  refine ⟨a,(mul_eq_zero.mp y).resolve_left (pow_ne_zero 2 np),p₁,?_⟩
  apply mul_left_cancel₀ np
  linear_combination w

private theorem slope_dimension {d : ℕ} (H : Poly k 2) (hH : H.IsHomogeneous 2) (nz : H ≠ 0)
    (S : Set (Vec k 16)) (U : k → Set (Vec k 16)) (size : ∀ a, dimAtMost (U a) d)
    (cover : ∀ z∈S, ∃ a : k, eval ![a,1] H=0 ∧ z∈U a) : dimAtMost S d := by
  obtain ⟨f,hf,form,_⟩ := binaryForm_univariate H hH
  have nf : f ≠ 0 := by rintro rfl; exact nz (by simpa using form.symm)
  let R := f.roots.toFinset
  let e := Fintype.equivFin R
  refine dimAtMost_subset (T:=⋃ i, U (e.symm i).val) ?_ (dimAtMost_iUnion_fin _ (fun i ↦ size _))
  intro z hz
  obtain ⟨a,root,yes⟩ := cover z hz
  have vanish : f.eval a=0 := by
    rw [←form,Polynomial.eval_homogenize hf _ (show (![a,1] : Vec k 2) 1 ≠ 0 from one_ne_zero)] at root
    simpa using root
  let t : R := ⟨a,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nf).mpr vanish)⟩
  exact Set.mem_iUnion.mpr ⟨e t,by simpa [t] using yes⟩

private def image {n : ℕ} (Y : Set (Vec k n)) (out : Fin 16 → Poly k n) : Set (Vec k 16) :=
  (fun x i ↦ eval x (out i)) '' Y

private theorem image_dim {n d : ℕ} (Y : Set (Vec k n)) (hy : dimAtMost Y d) (out : Fin 16 → Poly k n) :
    dimAtMost (image Y out) d := by
  have sub : image Y out ⊆ parametrizedImage (a:=0) Y out := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,hx,0,?_⟩
    rw [show Fin.append x (0 : Vec k 0)=x from funext (Fin.append_left x 0)]
  have bound := parametrizedImage_dimension (a:=0) Y out
  rw [Nat.cast_zero,add_zero] at bound
  exact dimAtMost_of_affineDim_le _ ((affineDim_mono sub).trans (bound.trans (affineDim_le_of_dimAtMost hy)))

/-- At rank two free scalar costs the two output frequencies, the normal
root H(p)=0 and the longitudinal shift equation. -/
theorem joint_rankTwo_codim [Infinite k] (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : (b 1).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (nz : H ≠ 0) :
    codimAtLeast (joint false P b H) 4 := by
  let out (a : k) : Fin 16 → Poly k 12 := Fin.append
    ![X 0,X 1,X 2,C a*X 3,X 3,-X 3*C (eval ![a,1] (b 1)),X 4,X 5] ![X 6,0,0,X 7,X 8,X 9,X 10,X 11]
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (slope_dimension (d:=12) H hH nz _
    (fun a ↦ image Set.univ (out a)) (fun a ↦ image_dim _ (dimAtMost_of_affineDim_le _ (affineDim_univ 12).le) _) ?_)⟩
  intro z hz
  let h : Vec k 8 := front (n:=8) z
  let l : Vec k 8 := back (m:=8) z
  obtain ⟨np,freq,displ⟩ := hz
  obtain ⟨a,root,p,w⟩ := shiftOnSlope false P b H hb hH h np displ
  have l₁ : l 1=0 := congrFun freq 0
  have l₂ : l 2=0 := congrFun freq 1
  let x : Vec k 12 := ![h 0,h 1,h 2,h 4,h 6,h 7,l 0,l 3,l 4,l 5,l 6,l 7]
  refine ⟨a,root,x,Set.mem_univ _,?_⟩
  funext i
  cases i using Fin.addCases (m:=8) (n:=8) with
  | left i =>
    change eval x (out a (i.castAdd 8)) = h i
    simp only [out,Fin.append_left]
    fin_cases i <;> simp [x,p,w]
  | right i =>
    change eval x (out a (i.natAdd 8)) = l i
    simp only [out,Fin.append_right]
    fin_cases i <;> simp [x,l₁,l₂]

private def cut (J : Mat k 2) : Poly k 11 :=
  4*X 6*X 7+X 8*(C (J 0 0)*X 8+C (J 0 1)*X 9)+X 9*(C (J 1 0)*X 8+C (J 1 1)*X 9)

private theorem cut_ne [NeZero (2:k)] (J : Mat k 2) : cut J ≠ 0 := by
  intro zero
  let x : Vec k 11 := ![0,0,0,0,0,0,1,1,0,0,0]
  have value := congrArg (eval x) zero
  have four : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  exact four (by simpa [cut,x] using value)

/-- On the free rank-two support the two zero-scalar frequency tests cut
the dimension to ten. The inverse-phase test is the proper hypersurface
4v₁ℓξ+ℓxᵀJℓx=0, including the chart v₁=0. -/
theorem deep_rankTwo_codim [Infinite k] [NeZero (2:k)] (J : Mat k 2) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : (b 1).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (nz : H ≠ 0) :
    codimAtLeast (deep J P b H) 6 := by
  let B := pencilTwist P
  let cross : Poly k 11 := C (B 0)*(C (J 0 0)*X 8+C (J 0 1)*X 9)+C (B 1)*(C (J 1 0)*X 8+C (J 1 1)*X 9)
  let out (a : k) : Fin 16 → Poly k 11 := Fin.append
    ![X 0,X 1,X 2,C a*X 3,X 3,-X 3*C (eval ![a,1] (b 1)),X 4,X 5]
    ![X 6,0,0,X 7*C (eval ![1,0] (b 0))+C ((2:k)⁻¹)*cross,X 10,X 7,X 8,X 9]
  let V := {x : Vec k 11 | eval x (cut J)=0}
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (slope_dimension (d:=10) H hH nz _
    (fun a ↦ image V (out a)) (fun _ ↦ image_dim _ (hypersurface_dimAtMost (d:=10) (cut_ne J)) _) ?_)⟩
  intro z hz
  let h : Vec k 8 := front (n:=8) z
  let l : Vec k 8 := back (m:=8) z
  obtain ⟨⟨np,freq,displ⟩,lin,inv⟩ := hz
  obtain ⟨a,root,p,w⟩ := shiftOnSlope false P b H hb hH h np displ
  have l₁ : l 1=0 := congrFun freq 0
  have l₂ : l 2=0 := congrFun freq 1
  let x : Vec k 11 := ![h 0,h 1,h 2,h 4,h 6,h 7,l 0,l 5,l 6,l 7,l 4]
  have eq : -(l 5)*l 0-quad J (xFrequency l)/4=0 := inv
  have linear : l 3-l 5*eval ![1,0] (b 0)-dot B (J *ᵥ xFrequency l)/2=0 := lin
  have four : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  field_simp [four] at eq
  have inV : x ∈ V := by
    change eval x (cut J)=0
    simp [cut,x]
    simp [quad,dot,xFrequency,mulVec,dotProduct,Fin.sum_univ_two] at eq
    linear_combination -eq
  refine ⟨a,root,x,inV,?_⟩
  funext i
  cases i using Fin.addCases (m:=8) (n:=8) with
  | left i =>
    change eval x (out a (i.castAdd 8)) = h i
    simp only [out,Fin.append_left]
    fin_cases i <;> simp [x,p,w]
  | right i =>
    change eval x (out a (i.natAdd 8)) = l i
    simp only [out,Fin.append_right]
    fin_cases i <;> simp [x,l₁,l₂,cross]
    simp [dot,xFrequency,mulVec,dotProduct,Fin.sum_univ_two] at linear
    linear_combination -linear

private def radicalCut (P : Pencil k 2) (a : k) : Poly k 11 :=
  2*(C (P.M₁ 1 0)*X 4+C (P.M₁ 1 1)*X 5)+X 3*C (eval ![a,1] (P.b 1))

private theorem radicalCut_ne [NeZero (2:k)] (P : Pencil k 2) (a : k)
    (regular : P.regular) (row : ∀ j, P.M₀ 1 j=0) : radicalCut P a ≠ 0 := by
  intro zero
  have test (x y : k) := congrArg (eval (![0,0,0,0,x,y,0,0,0,0,0] : Vec k 11)) zero
  obtain ⟨i,hi⟩ := transverseRow P regular row
  fin_cases i
  · exact (mul_ne_zero (NeZero.ne (2:k)) hi) (by simpa [radicalCut] using test 1 0)
  · exact (mul_ne_zero (NeZero.ne (2:k)) hi) (by simpa [radicalCut] using test 0 1)

/-- At rank one the original radical frequency vanishes, and the last
displacement coefficient cuts a proper hyperplane for each normal slope. -/
theorem joint_rankOne_codim [Infinite k] [NeZero (2:k)] (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (regular : P.regular) (row : ∀ j, P.M₀ 1 j=0)
    (hb : (b 1).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (nz : H ≠ 0) :
    codimAtLeast (joint true P b H) 6 := by
  let V (a : k) := {x : Vec k 11 | eval x (radicalCut P a)=0}
  let out (a : k) : Fin 16 → Poly k 11 := Fin.append
    ![X 0,X 1,X 2,C a*X 3,X 3,-X 3*C (eval ![a,1] (b 1)),X 4,X 5] ![X 6,0,0,X 7,X 8,X 9,X 10,0]
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (slope_dimension (d:=10) H hH nz _
    (fun a ↦ image (V a) (out a)) (fun a ↦ image_dim _ (hypersurface_dimAtMost (d:=10) (radicalCut_ne P a regular row)) _) ?_)⟩
  intro z hz
  let h : Vec k 8 := front (n:=8) z
  let l : Vec k 8 := back (m:=8) z
  obtain ⟨np,freq,displ⟩ := hz
  obtain ⟨a,root,p,w⟩ := shiftOnSlope true P b H hb hH h np displ
  have l₁ : l 1=0 := congrFun freq 0
  have l₂ : l 2=0 := congrFun freq 1
  have l₇ : l 7=0 := congrFun freq 2
  let x : Vec k 11 := ![h 0,h 1,h 2,h 4,h 6,h 7,l 0,l 3,l 4,l 5,l 6]
  have normal : (![h 3,h 4] : Vec k 2)=h 4 • ![a,1] := by funext i; fin_cases i <;> simp [p,mul_comm]
  have coords : h ∘ (![3,4] : Fin 2 → Fin 8)=![h 3,h 4] := by funext i; fin_cases i <;> rfl
  have rad : eval h (weights P b H 7)=0 := congrFun displ 2
  simp [weights,eval_rename,coords,row,Fin.sum_univ_two] at rad
  rw [normal,(P.bquad 1).eval_smul] at rad
  have inV : x ∈ V a := by
    change eval x (radicalCut P a)=0
    simp [radicalCut,x]
    apply mul_left_cancel₀ np
    linear_combination rad
  refine ⟨a,root,x,inV,?_⟩
  funext i
  cases i using Fin.addCases (m:=8) (n:=8) with
  | left i =>
    change eval x (out a (i.castAdd 8)) = h i
    simp only [out,Fin.append_left]
    fin_cases i <;> simp [x,p,w]
  | right i =>
    change eval x (out a (i.natAdd 8)) = l i
    simp only [out,Fin.append_right]
    fin_cases i <;> simp [x,l₁,l₂,l₇]

end DimensionGrowth.MovingEightFreeRay
