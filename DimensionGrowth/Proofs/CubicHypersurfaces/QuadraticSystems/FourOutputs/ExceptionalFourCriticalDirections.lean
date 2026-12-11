/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts

/-! The polar of the residual cubic on the binary displacement axis.
If both directions differentiated to multiples of x² on y=0, the
six-dimensional space x=y=0 would miss a normal derivative. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k]

@[expose] def binaryTail (u : Vec k 2) : Vec k 4 := ![0,0,u 0,u 1]

private def binaryCoordinates (e : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4) :
    (Vec k 6 × Vec k 2) ≃ₗ[k] Vec k 8 where
  toFun z := e.symm (![z.1 0,z.1 1,z.1 2,z.1 3],![z.2 0,z.2 1,z.1 4,z.1 5])
  invFun v := (![(e v).1 0,(e v).1 1,(e v).1 2,(e v).1 3,(e v).2 2,(e v).2 3],![(e v).2 0,(e v).2 1])
  left_inv z := by simp only [e.apply_symm_apply];apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv v := by
    apply e.injective
    simp only [e.apply_symm_apply]
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  map_add' u v := by
    rw [←map_add];congr 1
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  map_smul' r u := by
    rw [RingHom.id_apply,←map_smul];congr 1
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem residualBase {G : Poly k 4} [NeZero (2:k)] [NeZero (3:k)]
    (hg : G.IsHomogeneous 3) (u : Vec k 2) {c : k}
    (test : ∀ t : Vec k 4,t 1=0 → eval t (polar G (binaryTail u))=c*t 0^2) :
    eval (binaryTail u) G=0 ∧ eval (binaryTail u) (polar G ![1,0,0,0])=0 := by
  let v := binaryTail u
  let a : Vec k 4 := ![1,0,0,0]
  have atV : v ⬝ᵥ gradientAt G v=0 := by
    have h := test v rfl
    rw [eval_polar_eq_dot_gradient] at h
    exact h.trans (by simp [v,binaryTail])
  have euler := congrArg (eval v) hg.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] at euler
  change v ⬝ᵥ gradientAt G v=3*eval v G at euler
  have added : v ⬝ᵥ gradientAt G (a+v)=c*(a+v) 0^2 := (eval_polar_eq_dot_gradient ..).symm.trans (test (a+v) (by change (0:k)+0=0;ring))
  have origin : v ⬝ᵥ gradientAt G a=c*a 0^2 := (eval_polar_eq_dot_gradient ..).symm.trans (test a rfl)
  rw [cubicGradient_add hg,dotProduct_add,dotProduct_add,atV,add_zero] at added
  have same : (a+v) 0=a 0 := add_zero _
  rw [same,←origin] at added
  have middle : v ⬝ᵥ hessian G a *ᵥ v=2*(a ⬝ᵥ gradientAt G v) := by
    rw [cubicHessian_mul_swap hg a v,(hessian_isSymm G v).dotProduct_mulVec_comm,cubicHessian_mul_self hg,
      dotProduct_smul,smul_eq_mul]
  refine ⟨(mul_eq_zero.mp (euler.symm.trans atV)).resolve_left (NeZero.ne (3:k)),?_⟩
  rw [eval_polar_eq_dot_gradient]
  exact (mul_eq_zero.mp (middle.symm.trans (add_eq_left.mp added))).resolve_left (NeZero.ne (2:k))

/-- A singular cone of dimension four forces a binary displacement whose
derivative on y=0 is independent of x². Valid also in residue characteristic
greater than three. -/
theorem exists_criticalDirection_test [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (dim : affineDim (singularCone F)=4)
    (G : Poly k 4) (hg : G.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4)
    (form : ∀ h,eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 G) :
    ∃ u : Vec k 2,¬∃ c : k,∀ t : Vec k 4,t 1=0 → eval t (polar G (binaryTail u))=c*t 0^2 := by
  classical
  by_contra! all
  have base (u) := residualBase hg u (all u).choose_spec
  let E := binaryCoordinates e
  let L := E.toLinearMap.comp (LinearMap.inl k (Vec k 6) (Vec k 2))
  let J := (LinearMap.fst k (Vec k 6) (Vec k 2)).comp E.symm.toLinearMap
  let N := E.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 2))
  let P (x : Vec k 6) := binaryTail (back (m:=4) x)
  have source (x) : (e (L x)).2=P x := by
    change (e (e.symm _)).2=P x
    rw [e.apply_symm_apply];exact funext fun i ↦ by fin_cases i <;> rfl
  have radical (x) : output (P x)=0 := by funext i;fin_cases i <;> simp [P,binaryTail,output]
  have zero (x) : eval (L x) F=0 := by
    rw [form,source,radical,show dot (e (L x)).1 (0:Vec k 4)=0 from dotProduct_zero _,zero_add]
    exact (base _).1
  let a : Vec k 2 := ![1,0]
  have na : a≠0 := fun eq ↦ one_ne_zero (congrFun eq 0)
  have normal : (e (N a)).2=(![1,0,0,0] : Vec k 4) := by
    change (e (e.symm _)).2=_
    rw [e.apply_symm_apply];exact funext fun i ↦ by fin_cases i <;> rfl
  obtain ⟨x,nz⟩ := codimensionTwoSpan_normalPolar hom L J (fun x ↦ by simp [J,L])
    N E (fun x t ↦ by change E (x,t)=E (x,0)+E (0,t);rw [←map_add];simp) zero (d:=4) dim (by decide) a na
  have val (v) : eval v F=dot (e.toLinearMap v).1 ((ExceptionalFour.normal G hg).mapValue (e.toLinearMap v).2)+
      eval (e.toLinearMap v).2 (ExceptionalFour.normal G hg).residual := by rw [normal_value];exact form v
  have polarEq := normalModel_basePolar (ExceptionalFour.normal G hg) e.toLinearMap val (L x) (N a)
    (by rw [normal_value];exact (source x) ▸ radical x)
  have first (i : Fin 4) : eval (P x) (polar (forms k i) ![1,0,0,0])=0 := by
    fin_cases i <;> simp [polar,forms,Fin.sum_univ_four,P,binaryTail,pderiv_X,smul_eq_mul]
  apply nz
  rw [polarEq]
  change (∑ i,(e (L x)).1 i * eval (e (L x)).2 (polar (forms k i) (e (N a)).2))+eval (e (L x)).2 (polar G (e (N a)).2)=0
  simp only [source,normal,first,mul_zero,Finset.sum_const_zero,zero_add]
  exact (base _).2

end DimensionGrowth.ExceptionalFour
