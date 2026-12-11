/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks

/-! Opposite nonzero scalars in the original five-plus-two-plus-three
presentation. The two endpoint masks survive the elimination of the
free coordinates and the full binary quadratic block is retained. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

def oppositePoint (x : Vec k 3) (b : k) : Vec k (3+2) := Fin.append x ![b,-b]

@[simp] theorem oppositePoint_front (x : Vec k 3) (b : k) : front (oppositePoint x b)=x := funext (Fin.append_left x ![b,-b])

@[simp] theorem oppositePoint_back (x : Vec k 3) (b : k) : back (oppositePoint x b)=![b,-b] := funext (Fin.append_right x ![b,-b])

def oppositeFiber (p : Vec k 3) (v : Vec k 5) (b : k) : Finset (Vec k 3) :=
  Finset.univ.filter fun x ↦ M.ternary.mapValue x≠0 ∧ M.ternary.mapValue (x+p)≠0 ∧
    b • M.ternary.mapValue x+(-b) • M.ternary.mapValue (x+p)= -v

def oppositeTransform (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) : ℂ :=
  (Fintype.card k:ℂ)^3*∑ b : k,if b=0 then 0 else
    ∑ x∈M.oppositeFiber p v b,M.slice ψ d h w p l (oppositePoint x b)

theorem oppositeCoefficient (p x : Vec k 3) (b : k) :
    M.coefficient p (oppositePoint x b)= -b*M.factor p := by
  simp only [coefficient,oppositePoint_front,oppositePoint_back,Matrix.cons_val_zero,Matrix.cons_val_one,map_add]
  ring

theorem scalarPiece_opposite (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10) :
    scalarPiece ψ F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0} (fun _ _ b r ↦ r≠0 ∧ b= -r) h l=
    M.oppositeTransform ψ (back (e h).2) (back (tangentCovector e l)) (normalCovector e l)
      (e h).1 (front (e h).2) (front (tangentCovector e l)) := by
  classical
  let N := M.ternary
  let H (z : Vec k (2+3)) := N.mapValue (back z)
  let G (z : Vec k (2+3)) := M.tailValue (front z) (back z)
  let O := {z : Vec k (2+3) | H z≠0}
  let d := (e h).1
  let hw : Vec k 2 := front (e h).2
  let p : Vec k 3 := back (e h).2
  let v := normalCovector e l
  let w : Vec k 2 := front (tangentCovector e l)
  let Λ : Vec k 3 := back (tangentCovector e l)
  have vals (a z) : eval (e.symm (a,z)) F=dot a (H z)+G z := by
    have eq := form a (front (m:=2) z) (back (m:=2) z)
    rw [show Fin.append (front (m:=2) z) (back (m:=2) z)=z from Fin.append_castAdd_natAdd ..] at eq
    exact eq
  change scalarPiece ψ F {y | (e y).2∈O} _ h l=_
  rw [normalPair_sumCoordinatesOnWhere F e O H G vals ψ nt h l (fun _ b r ↦ r≠0 ∧ b= -r)]
  have pos : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^5=(Fintype.card k:ℂ)^3 by field_simp]
  unfold oppositeTransform
  apply congrArg ((Fintype.card k:ℂ)^3*·)
  apply Finset.sum_congr rfl
  intro b _
  by_cases nb : b=0
  · subst b
    simp
  rw [ite_eq_right nb,Finset.sum_eq_single (-b)]
  · let frame := splitEndpointCoordinates k 2 3
    rw [←frame.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    unfold oppositeFiber
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have head (a : Vec k 2) : front (frame.symm (a,x))=a := funext (Fin.append_left a x)
    have tail (a : Vec k 2) : back (frame.symm (a,x))=x := funext (Fin.append_right a x)
    have ph (a : Vec k 2) : front (frame.symm (a,x)+(e h).2)=a+hw := funext fun i ↦
      congrArg (·+hw i) (congrFun (head a) i)
    have pt (a : Vec k 2) : back (frame.symm (a,x)+(e h).2)=x+p := funext fun i ↦
      congrArg (·+p i) (congrFun (tail a) i)
    have cov (a : Vec k 2) : dot (tangentCovector e l) (frame.symm (a,x))=dot w a+dot Λ x := by
      change (tangentCovector e l) ⬝ᵥ Fin.append a x=_
      rw [dotProduct,Fin.sum_univ_add (a:=2) (b:=3)]
      simp only [Fin.append_left,Fin.append_right];rfl
    let test := N.mapValue x≠0 ∧ N.mapValue (x+p)≠0 ∧ b • N.mapValue x+(-b) • N.mapValue (x+p)= -v
    have act (a : Vec k 2) : (((frame.symm (a,x)∈O ∧ frame.symm (a,x)+(e h).2∈O) ∧ -b≠0 ∧ b= - -b) ∧
        b • H (frame.symm (a,x))+(-b) • H (frame.symm (a,x)+(e h).2)= -normalCovector e l) ↔ test := by
      simp [test,O,H,tail,pt,nb,and_assoc,v]
    change _=if test then M.slice ψ d hw w p Λ (oppositePoint x b) else 0
    simp only [LinearEquiv.coe_toEquiv]
    simp_rw [act]
    by_cases keep : test
    · simp only [keep,ite_true]
      unfold slice
      simp only [oppositePoint_front,oppositePoint_back,Matrix.cons_val_zero,Matrix.cons_val_one]
      apply Finset.sum_congr rfl
      intro a _
      apply congrArg ψ
      simp only [G,H,head,tail,ph,pt,cov]
      change _=b*M.tailValue a x+(-b)*(dot (e h).1 (N.mapValue (x+p))+M.tailValue (a+hw) (x+p))+dot w a+dot Λ x
      ring
    · simp [keep]
  · intro r _ diff
    have nr : b≠ -r := fun eq ↦ diff (by rw [eq,neg_neg])
    simp [nr]
  · simp

/-- The free-coordinate equation on each opposite slice is affine
linear in the ternary variable, even in characteristic three. -/
theorem oppositeFiber_equation [NeZero (2:k)] (p : Vec k 3) (v : Vec k 5) {b : k} {x : Vec k 3}
    (hx : x∈M.oppositeFiber p v b) :
    b • (((jacobian M.ternary.outputs p).mulVecLin x)+M.ternary.mapValue p)=v := by
  have raw := (Finset.mem_filter.mp hx).2.2.2
  have add : M.ternary.mapValue (x+p)=M.ternary.mapValue x+M.ternary.mapValue p+
      (jacobian M.ternary.outputs p).mulVecLin x := by
    funext i
    let A := quadricHessian k 3 (M.ternary.outputs i)
    obtain ⟨sym,_,values⟩ := quadricHessian_spec (M.ternary.quadratic i)
    have diag (z : Vec k 3) : z ⬝ᵥ A *ᵥ z=2*eval z (M.ternary.outputs i) := values z
    have plus := diag (x+p)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=p) (y:=x)] at plus
    change eval (x+p) (M.ternary.outputs i)=eval x (M.ternary.outputs i)+eval p (M.ternary.outputs i)+
      (jacobian M.ternary.outputs p).row i ⬝ᵥ x
    rw [NormalForms.jacobian_quadric_row,dotProduct_comm _ x]
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination diag x + diag p - plus
  rw [add] at raw
  funext i
  have h := congrFun raw i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply] at h ⊢
  linear_combination -h

end DimensionGrowth.SixPolarBinaryModel
