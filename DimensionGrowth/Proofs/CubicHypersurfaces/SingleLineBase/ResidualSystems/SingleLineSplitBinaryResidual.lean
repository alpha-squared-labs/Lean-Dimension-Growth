/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryPlaneResidualTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight

/-! A split small-fibre presentation with nonzero residual binary
cubic on its base line. Its free gradient is the actual output vector,
so the unique-scale condition follows from the retained mask. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.RationalPlaneZeroCentre
variable {k : Type} [Field k] {n f : ℕ}

def splitBaseFrame (s : Vec k n ≃ₗ[k] (Vec k f × Vec k 4)) (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)) :
    Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k 2) :=
  (((s.trans ((LinearEquiv.refl k _).prodCongr j)).trans (LinearEquiv.prodAssoc k _ _ _).symm).trans
    ((splitEndpointCoordinates k f 2).symm.prodCongr (LinearEquiv.refl k _)))

def residualRestriction (M : NormalForms k 4 f) (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)) : Poly k 2 :=
  linearPullback (j.symm.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2))) M.residual

theorem splitBase_normal (s : Vec k n ≃ₗ[k] (Vec k f × Vec k 4)) (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2))
    (l : Vec k n) : front (m:=f) (n:=2) (normalCovector (splitBaseFrame s j) l)=normalCovector s l := by
  funext i
  apply congrArg (dot l)
  change s.symm (front (Pi.single (i.castAdd 2) 1),j.symm (back (Pi.single (i.castAdd 2) 1),0))=s.symm (Pi.single i 1,0)
  congr 1
  have a : front (m:=f) (n:=2) (Pi.single (i.castAdd 2) (1:k))=Pi.single i 1 := by
    funext b;simp [front,Pi.single_apply,Fin.castAdd_inj]
  have b : back (m:=f) (n:=2) (Pi.single (i.castAdd 2) (1:k))=0 := by
    funext b
    have disjoint : b.natAdd f≠i.castAdd 2 := fun eq ↦ by have bad := congrArg Fin.val eq; simp at bad; omega
    simp [back,disjoint]
  rw [a,b,show j.symm ((0:Vec k 2),0)=0 from j.symm.map_zero]

/-- Differentiating in each original free direction gives the quadratic
output even in the finite field, by comparing the two opposite slopes. -/
theorem split_freeGradient [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (s : Vec k n ≃ₗ[k] (Vec k f × Vec k 4)) (M : NormalForms k 4 f)
    (form : ∀ a x,eval (s.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual) (h : Vec k n) :
    normalCovector s (gradientAt F h)=M.mapValue (s h).2 := by
  funext i
  let a : Vec k f := Pi.single i 1
  let v := s.symm (a,0)
  let H := M.mapValue (s h).2
  have zeroVal : M.mapValue 0=0 := funext fun r ↦ by
    change eval 0 (M.outputs r)=0
    simpa using (M.quadratic r).eval_smul (0:k) (0:Vec k 4)
  have zeroG : eval (0:Vec k 4) M.residual=0 := by simpa using M.cubic.eval_smul (0:k) (0:Vec k 4)
  have fv : eval v F=0 := by rw [show eval v F=_ from form a 0,zeroVal,zeroG];exact add_zero _ |>.trans (dotProduct_zero _)
  have model (x : Vec k n) : eval x F=dot (s x).1 (M.mapValue (s x).2)+eval (s x).2 M.residual := by
    simpa using form (s x).1 (s x).2
  have shifted (t : k) : eval (h+t • v) F=eval h F+t*H i := by
    rw [model,model h,map_add,map_smul,show s v=(a,0) from s.apply_symm_apply _]
    change ((s h).1+t • a) ⬝ᵥ M.mapValue ((s h).2+t • 0)+eval ((s h).2+t • 0) M.residual=_ 
    rw [smul_zero,add_zero,add_dotProduct,smul_dotProduct,smul_eq_mul,single_one_dotProduct]
    change (s h).1 ⬝ᵥ H+t*H i+_=((s h).1 ⬝ᵥ H+_)+t*H i
    ring
  have slopes (t : k) : t*H i=t*(v ⬝ᵥ gradientAt F h)+t^2*(h ⬝ᵥ gradientAt F v) := by
    have eq := cubic_add_polars hom h (t • v)
    simp only [hom.eval_smul,fv,mul_zero,add_zero,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at eq
    change eval (h+t • v) F=eval h F+(t • v) ⬝ᵥ gradientAt F h+h ⬝ᵥ (t^2 • gradientAt F v) at eq
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,shifted] at eq
    linear_combination eq
  have l := slopes 1
  have r := slopes (-1)
  change gradientAt F h ⬝ᵥ v=H i
  rw [dotProduct_comm]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination r-l

theorem splitPlaneShape (F : Poly k n) (s : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)) (M : NormalForms k 4 f)
    (form : ∀ a x,eval (s.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual)
    (base : ∀ y,M.mapValue y=0 ↔ (j y).2=0) (a : Vec k (f+2)) :
    eval ((splitBaseFrame s j).symm (a,0)) F=eval (back (m:=f) (n:=2) a) (residualRestriction M j) := by
  change eval (s.symm (front a,j.symm (back a,0))) F=_ 
  rw [form,show M.mapValue (j.symm (back a,0))=0 from (base _).mpr (by rw [j.apply_symm_apply]),
    show dot (front (m:=f) (n:=2) a) (0:Vec k f)=0 from dotProduct_zero _,zero_add]
  exact (eval_linearPullback (j.symm.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2)))
    (back (m:=f) (n:=2) a) M.residual).symm

theorem split_piece [Fintype k] (F : Poly k n) (s : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)) (M : NormalForms k 4 f)
    (base : ∀ y,M.mapValue y=0 ↔ (j y).2=0) (ψ : AddChar k ℂ) (h l : Vec k n) :
    scalarPiece ψ F {x | M.mapValue (s x).2≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧
      M.mapValue (s (x+(r/(b+r)) • h)).2=0) h l=piece F (splitBaseFrame s j) ψ h l := by
  unfold piece
  congr 1
  · ext x;exact not_congr (base _)
  · funext z x b r
    apply propext
    exact and_congr_right fun _ ↦ base _

/-- With the original two endpoint masks and the base-plane centre,
every nonzero binary residual has the half-power estimate at all
shifts outside the base, uniformly in the presentation and twist. -/
theorem split_binary_halfPower [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (s : Vec k n ≃ₗ[k] (Vec k f × Vec k 4)) (j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2))
    (M : NormalForms k 4 f) (form : ∀ a x,eval (s.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual)
    (base : ∀ y,M.mapValue y=0 ↔ (j y).2=0) (nz : residualRestriction M j≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (p3 : ringChar k≠3) (size : 3<Fintype.card k) (h l : Vec k n)
    (active : M.mapValue (s h).2≠0) :
    ‖scalarPiece ψ F {x | M.mapValue (s x).2≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧
      M.mapValue (s (x+(r/(b+r)) • h)).2=0) h l‖≤2*residueSize k^f*Real.sqrt (residueSize k) := by
  let e := splitBaseFrame s j
  let P := residualRestriction M j
  have onPlane := splitPlaneShape F s j M form base
  have outside : (e h).2≠0 := fun eq ↦ active ((base _).mpr eq)
  have grad : front (m:=f) (n:=2) (normalCovector e (gradientAt F h))≠0 := by
    rw [show e=splitBaseFrame s j from rfl,splitBase_normal,split_freeGradient F hom s M form];exact active
  have bnd := (binary_halfPower F hom e P (homogeneous_linearPullback _ M.cubic) nz onPlane h l outside grad ψ nt p3 size).2
  rw [split_piece F s j M base]
  exact bnd

end DimensionGrowth.RationalPlaneZeroCentre
