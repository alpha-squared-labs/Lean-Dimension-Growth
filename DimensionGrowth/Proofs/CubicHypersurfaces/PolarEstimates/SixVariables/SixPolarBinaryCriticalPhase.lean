/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeCritical
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! The actual opposite critical phase is a quadratic polynomial in its
ternary variable. On a moving affine line its potentially exceptional
linear frequency is independent of the scalar being summed. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

def oppositeQuadraticMap : (Vec k 3 × Vec k 5 × Vec k 2) →ₗ[k] Poly k 3 :=
  let A := (Fintype.linearCombination k (fun i ↦ pderiv i M.ternary.residual)).comp (LinearMap.fst k _ _)
  let snd := LinearMap.snd k (Vec k 3) (Vec k 5 × Vec k 2)
  let H := (Fintype.linearCombination k M.ternary.outputs).comp ((LinearMap.fst k _ _).comp snd)
  let D := (Fintype.linearCombination k M.mixed).comp ((LinearMap.snd k _ _).comp snd)
  show _ from -(A+H+D)

theorem oppositeQuadratic_hom (p : Vec k 3) (d : Vec k 5) (h : Vec k 2) :
    (M.oppositeQuadraticMap (p,d,h)).IsHomogeneous 2 := by
  have sums {m} (P : Fin m → Poly k 3) (hom : ∀ i,(P i).IsHomogeneous 2) (u : Vec k m) :
      (Fintype.linearCombination k P u).IsHomogeneous 2 := by
    rw [Fintype.linearCombination_apply]
    apply IsHomogeneous.sum
    intro i _
    rw [smul_eq_C_mul]
    exact (hom i).C_mul _
  exact (((sums (fun i ↦ pderiv i M.ternary.residual) (fun i ↦ M.ternary.cubic.pderiv) p).add (sums _ M.ternary.quadratic d)).add (sums _ M.homogeneous h)).neg

theorem oppositeQuadratic_eval (p x : Vec k 3) (d : Vec k 5) (h : Vec k 2) :
    eval x (M.oppositeQuadraticMap (p,d,h))=
      -(eval x (polar M.ternary.residual p)+dot d (M.ternary.mapValue x)+dot h (M.linearTerm x)) := by
  simp [oppositeQuadraticMap,Fintype.linearCombination_apply,polar,smul_eq_C_mul,dot,NormalForms.mapValue,linearTerm]

def oppositePairing (t u : Vec k 3) : (Vec k 3 × Vec k 5 × Vec k 2) →ₗ[k] k where
  toFun g := t ⬝ᵥ ((quadricHessian k 3 (M.oppositeQuadraticMap g)) *ᵥ u)
  map_add' a b := by simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' s a := by simp [Matrix.smul_mulVec,dotProduct_smul]

theorem oppositePairing_add_smul (t u z : Vec k 3) (a b : k) (g : Vec k 3 × Vec k 5 × Vec k 2) :
    M.oppositePairing (a • t+b • z) u g=a*M.oppositePairing t u g+b*M.oppositePairing z u g := by
  simp [oppositePairing,add_dotProduct,smul_dotProduct]

def criticalBasePhase (p : Vec k 3) (d : Vec k 5) (h : Vec k 2) (x : Vec k 3) : k :=
  eval x M.ternary.residual-(dot d (M.ternary.mapValue (x+p))+M.tailValue h (x+p))

theorem constantPhase_opposite [Fintype k] (p l x : Vec k 3) (d : Vec k 5) (h : Vec k 2) (b : k) :
    M.constantPhase d h p l (oppositePoint x b)=b*M.criticalBasePhase p d h x+dot l x := by
  dsimp only [constantPhase]
  simp only [oppositePoint_front,oppositePoint_back,cons_val_zero,cons_val_one,criticalBasePhase]
  ring

/-- Keep the quadratic part linear in the displacement and twists.
Lower terms may depend on all three parameters. -/
theorem criticalBasePhase_decompose [Fintype k] [NeZero (2:k)] (p : Vec k 3) (d : Vec k 5) (h : Vec k 2) :
    ∃ (L : Module.Dual k (Vec k 3)) (c : k),∀ x,M.criticalBasePhase p d h x=
      eval x (M.oppositeQuadraticMap (p,d,h))+L x+c := by
  let dual := dotProductEquiv k
  let J := (jacobian M.ternary.outputs p).mulVecLin
  let D := (jacobian M.mixed p).mulVecLin
  let L := -(dual (Fin 3) (gradientAt M.ternary.residual p)+(dual (Fin 5) d).comp J+
    (dual (Fin 2) h).comp D+(quad M.matrix h) • M.factor)
  let c := -(eval p M.ternary.residual+dot d (M.ternary.mapValue p)+dot h (M.linearTerm p)+M.factor p*quad M.matrix h)
  refine ⟨L,c,fun x ↦ ?_⟩
  have qs : M.ternary.mapValue (x+p)=M.ternary.mapValue x+M.ternary.mapValue p+J x :=
    quadric_shift _ M.ternary.quadratic p x
  have ds : M.linearTerm (x+p)=M.linearTerm x+M.linearTerm p+D x :=
    quadric_shift _ M.homogeneous p x
  rw [criticalBasePhase,tailValue,qs,ds,map_add,cubicMixedAddition M.ternary.cubic,eval_polar_eq_dot_gradient M.ternary.residual x p,
    M.oppositeQuadratic_eval]
  change _=_+-((gradientAt M.ternary.residual p ⬝ᵥ x)+dot d (J x)+dot h (D x)+(quad M.matrix h)*M.factor x)+c
  have eqdot {m} (a b : Vec k m) : dot a b=a ⬝ᵥ b := rfl
  simp only [eqdot,dotProduct_add,add_dotProduct]
  rw [dotProduct_comm (M.linearTerm x) h,dotProduct_comm (M.linearTerm p) h,dotProduct_comm (D x) h,
    dotProduct_comm x (gradientAt M.ternary.residual p)]
  simp only [c,eqdot]
  ring

private theorem quadratic_line [NeZero (2:k)] {Q : Poly k 3} (hom : Q.IsHomogeneous 2) (x u : Vec k 3) (s : k) :
    eval (x+s • u) Q=eval x Q+s*(x ⬝ᵥ (quadricHessian k 3 Q *ᵥ u))+s^2*eval u Q := by
  obtain ⟨sym,_,diag⟩ := quadricHessian_spec hom
  change ∀ z,z ⬝ᵥ ((quadricHessian k 3 Q) *ᵥ z)=2*eval z Q at diag
  have eq := diag (x+s • u)
  rw [mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,sym.dotProduct_mulVec_comm (x:=u) (y:=x),diag x,diag u] at eq
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -eq

/-- Once the ternary centre is t/b+y, the two terms in the scalar-line
linear coefficient have the form b A and a fixed affine twist. -/
theorem oppositePhase_line [Fintype k] [NeZero (2:k)] (p l u t y : Vec k 3) (d : Vec k 5) (h : Vec k 2) :
    ∃ A : k,∀ b : k,b≠0 → ∀ s : k,
      let x := b⁻¹ • t+y
      M.constantPhase d h p l (oppositePoint (x+s • u) b)=
        b*eval u (M.oppositeQuadraticMap (p,d,h))*s^2+
        (b*A+(dot l u+M.oppositePairing t u (p,d,h)))*s+M.constantPhase d h p l (oppositePoint x b) := by
  obtain ⟨L,c,form⟩ := M.criticalBasePhase_decompose p d h
  refine ⟨M.oppositePairing y u (p,d,h)+L u,?_⟩
  intro b nb s x
  rw [M.constantPhase_opposite,M.constantPhase_opposite,form,form,quadratic_line (M.oppositeQuadratic_hom p d h),
    map_add,map_smul]
  change b*((_+s*(x ⬝ᵥ _)+_)+(L x+s*L u)+c)+(_ ⬝ᵥ (x+s • u))=_
  have eqdot {m} (a b : Vec k m) : dot a b=a ⬝ᵥ b := rfl
  simp only [eqdot,oppositePairing,LinearMap.coe_mk,AddHom.coe_mk,dotProduct_add,dotProduct_smul,smul_eq_mul]
  simp only [x,add_dotProduct,smul_dotProduct,smul_eq_mul]
  field_simp
  ring

end DimensionGrowth.SixPolarBinaryModel
