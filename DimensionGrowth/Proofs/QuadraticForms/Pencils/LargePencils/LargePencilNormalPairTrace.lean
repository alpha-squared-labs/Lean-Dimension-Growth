/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalInverseTrace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomialValues
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The regular barycentre at a fixed original scalar pair has the
same two-dimensional signed sum as the bounded joint Fourier family. -/
public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

/-- The exact finite-field identity needed for both small widths in the count for large regular
binary pencils. -/
theorem normalPair_planeTrace (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ)
    (a : Vec k 2) (h w : Vec k (m+2)) (ns : a 0+a 1≠0) :
    let r := a 1/(a 0+a 1)
    let u := (a 0+a 1)*r*(1-r)
    let f := w+u • gradientAt F h
    let T := normalInverseTwists (normalScalar k m) (pencilPolynomial P).det (normalEndpointMask P) (normalPlanePolynomial F P)
    extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append (normalParameter a h (front (n:=2) w)) (back (m:=m) w))=
      ∑ t : Vec k 2,if regularMember P t ∧ rayEndpointPair P (back (m:=m) h) r t then
        (quadraticChar k (P.matrix t).det:ℂ)*ψ ((a 0+a 1)*pencilPhase P ((a 0+a 1)⁻¹ • front (n:=2) f) 0 t+dot (back (m:=m) f) t) else 0 := by
  intro r u f T
  let v := front (n:=2) w
  let z := normalParameter a h v
  have scalar : eval z (normalScalar k m)=a 0+a 1 := normalScalar_eval a h v
  have det (t : Vec k 2) : eval t (pencilPolynomial P).det=(P.matrix t).det := by rw [RingHom.map_det,eval_matrix]
  rw [normalInverseTwists_trace _ _ _ _ ψ z (back w) (scalar ▸ ns)]
  simp only [scalar,det]
  apply sum_congr rfl; intro t _
  simp only [z,normalEndpointMask_eval,normalPlanePolynomial_eval]
  simp only [regularMember,r]
  have phase : (a 0+a 1)*pencilPhase P ((a 0+a 1)⁻¹ • (v+u • front (n:=2) (gradientAt F h))) 0 t +
        dot (u • back (m:=m) (gradientAt F h)) t+dot (back (m:=m) w) t =
      (a 0+a 1)*pencilPhase P ((a 0+a 1)⁻¹ • front (n:=2) f) 0 t+dot (back (m:=m) f) t := by
    rw [show v+u • front (n:=2) (gradientAt F h)=front (n:=2) f from rfl]
    change _ + (u • back (m:=m) (gradientAt F h)) ⬝ᵥ t + (back (m:=m) w) ⬝ᵥ t =
      _ + (back (m:=m) w+u • back (m:=m) (gradientAt F h)) ⬝ᵥ t
    rw [add_dotProduct]; abel
  split
  next yes =>
    apply Eq.trans (congrArg (fun x ↦ (quadraticChar k (P.matrix t).det:ℂ)*ψ x) phase)
    symm
    exact ite_eq_left yes
  next no =>
    symm
    exact ite_eq_right no

end DimensionGrowth.Pencil
