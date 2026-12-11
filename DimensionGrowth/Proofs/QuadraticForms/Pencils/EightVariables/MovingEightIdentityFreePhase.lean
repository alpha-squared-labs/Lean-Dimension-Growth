/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentreTotal
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentityScalar

/-! The centred phase at the free scalar of the sheared regular identity
model. The normal shift is zero and the two scalar-coordinate endpoint
tests leave precisely the punctured ratio line when the scalar shift is nonzero. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

def freeSource (t z : Vec k 2) : Vec k 5 := ![t 0,t 1,0,z 0,z 1]

def freeLinearValue (P : Pencil k 2) (h : Vec k 8) (t : Vec k 2) : k :=
  h 5*(h 0*t 0+h 1*t 1) + quad (P.matrix t) ![h 6,h 7]

omit [Field k] in
private theorem pairAppend (a : Vec k 3) (y : Vec k 5) :
    Fin.append a y = ![a 0,a 1,a 2,y 0,y 1,y 2,y 3,y 4] := by
  funext i
  cases i using Fin.addCases (m:=3) (n:=5) with
  | left i => rw [Fin.append_left]; fin_cases i <;> rfl
  | right i => rw [Fin.append_right]; fin_cases i <;> rfl

variable [NeZero (2:k)] [NeZero (3:k)]

/-- At `p=0` the cubic vanishes at the shift and its polar in the entire
remaining regular centre equals the printed linear form, independently of `Z`. -/
theorem freeSource_polar {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (model : ∀ (a : Vec k 3) (y : Vec k 5),
      eval (Fin.append a y) F = dot a (output 0 H y)+remainder P y)
    (h : Vec k 8) (p₀ : h 3=0) (p₁ : h 4=0) (t z : Vec k 2) : eval h F=0 ∧
      dot (Fin.append (0 : Vec k 3) (freeSource t z)) (gradientAt F h) = freeLinearValue P h t := by
  let c : Vec k 3 := ![h 0,h 1,h 2]
  let move := Fin.append (0 : Vec k 3) (freeSource t z)
  let up : Vec k 5 := ![t 0,t 1,h 5,h 6+z 0,h 7+z 1]
  let down : Vec k 5 := ![-t 0,-t 1,h 5,h 6-z 0,h 7-z 1]
  have head : h = Fin.append c ![0,0,h 5,h 6,h 7] := by
    funext i; fin_cases i <;> simp [c,pairAppend,p₀,p₁]
  have plus : h+move = Fin.append c up := by
    funext i; fin_cases i <;> simp [c,up,move,freeSource,pairAppend,p₀,p₁]
  have minus : h-move = Fin.append c down := by
    funext i; fin_cases i <;> simp [c,down,move,freeSource,pairAppend,p₀,p₁]
  have n0 : normal ![0,0,h 5,h 6,h 7] = 0 := by funext i; fin_cases i <;> rfl
  have nt : normal (freeSource t z)=t := by funext i; fin_cases i <;> rfl
  have nu : normal up=t := by funext i; fin_cases i <;> rfl
  have nd : normal down= -t := by funext i; fin_cases i <;> rfl
  have H0 : eval (0 : Vec k 2) H=0 := by simpa using hH.eval_smul (0:k) 0
  have C0 : eval (0 : Vec k 2) P.C=0 := by simpa using P.cubic.eval_smul (0:k) 0
  have B0 (i) : eval (0 : Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
  have even {Q : Poly k 2} (q : Q.IsHomogeneous 2) : eval (-t) Q=eval t Q := by simpa using q.eval_smul (-1:k) t
  have odd : eval (-t) P.C = -eval t P.C := by simpa [pow_succ] using P.cubic.eval_smul (-1:k) t
  constructor
  · rw [head,model]
    simp only [output,remainder,n0,H0,C0,B0]
    simp [quad,dot,Pencil.matrix,Fin.sum_univ_three]
  have diff := cubic_direction_difference hom h move
  rw [plus,minus,model,model,show move = Fin.append 0 (freeSource t z) from rfl,model] at diff
  change dot (Fin.append (0 : Vec k 3) (freeSource t z)) (gradientAt F h) = _
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  calc
    _ = (dot c (output 0 H up)+remainder P up) - (dot c (output 0 H down)+remainder P down) -
        2*(dot (0 : Vec k 3) (output 0 H (freeSource t z))+remainder P (freeSource t z)) := by linear_combination -diff
    _ = _ := by
      simp only [output,remainder,nt,nu,nd,even hH,even (P.bquad _),odd]
      simp [freeLinearValue,quad,dot,mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three,c,up,down,
        freeSource,Pencil.matrix]
      ring

/-- The `ρ` dependence of the genuine centre phase is precisely the quadratic
`σρ(1-ρ)L(t)-ρΛ(h)` at fixed `σ`, binary parameter and pencil coordinate. -/
theorem freeSource_phase {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (model : ∀ (a : Vec k 3) (y : Vec k 5),
      eval (Fin.append a y) F = dot a (output 0 H y)+remainder P y)
    (h l : Vec k 8) (p₀ : h 3=0) (p₁ : h 4=0) (t z : Vec k 2) (σ r : k) (nr : r≠0) (one : r≠1) :
    phase F P h l (σ*(r*(1-r))) r (freeSource t z) =
      (σ*remainder P (freeSource t z) + dot l (Fin.append (0 : Vec k 3) (freeSource t z))) +
        (σ*(r*(1-r))*freeLinearValue P h t-r*dot l h) := by
  obtain ⟨fh,polar⟩ := freeSource_polar hom P H hH model h p₀ p₁ t z
  let y := Fin.append (0 : Vec k 3) (freeSource t z)
  have tear (U : k) : dot (l+U • gradientAt F h) y = dot l y + U*dot y (gradientAt F h) := by
    change (l+U • gradientAt F h) ⬝ᵥ y = l ⬝ᵥ y+U*(y ⬝ᵥ gradientAt F h)
    rw [add_dotProduct,smul_dotProduct,dotProduct_comm y]; rfl
  rw [phase,mul_div_cancel_right₀ _ (mul_ne_zero nr (sub_ne_zero.mpr one.symm)),tear,polar,fh]
  ring

end DimensionGrowth.MovingEightPair
