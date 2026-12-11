/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisMoving
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputBinaryAxisOscillation
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisCritical

/-! Summing the free z-line for a double axis root retains three entries
of the binary second-moment matrix, together with the original two masks. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.SixOutputDoubleAxis
open SixOutputMixedFrame SixOutputPureAxis
variable {k : Type} [Field k]

def selected (P W V U T b r x w : k) : Prop :=
  allowed P W V U b r x w ∧ b*w^2+r*(w+W)^2= -T

def weightedPhase (c d P Z W C D L E b r x w : k) : k :=
  phase P W C D L E r x w+r*c*Z*(w+W)^2+d*(b*w^3+r*(w+W)^3)

variable [Fintype k]

def scalarTrace (ψ : AddChar k ℂ) (c d P Z W V U T C D L E : k) : ℂ :=
  ∑ b : k,∑ r : k,∑ x : k,∑ w : k,if selected P W V U T b r x w then
    ψ (weightedPhase c d P Z W C D L E b r x w) else 0

/-- The three output constraints in the scalar sum include the exact
z-line character equation; its constant is the actual tangent frequency. -/
theorem critical_trace {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c d : k) (nc : c≠0)
    (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)+SixOutputBinaryAxis.residual 0 c d s)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (V U : k)
    (py : (e h).2 1=0) (v : normalCovector e l=plane V U) :
    let p := (e h).2
    let f := (e h).1
    let m := tangentCovector e l
    scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep p (e y).2 b r) h l =
      (Fintype.card k : ℂ)^5*scalarTrace ψ c d (p 0) (p 2) (p 3) V U (m 2/c) (f 0) (f 3) (m 0) (m 3) := by
  intro p f m
  let q : ℂ := Fintype.card k
  let G := SixOutputBinaryAxis.residual 0 c d
  let I (b r : k) (s : Vec k 4) := if (((values s≠0 ∧ values (s+p)≠0) ∧ keep p s b r) ∧
      b • values s+r • values (s+p)= -plane V U) then
      ψ (b*G s+r*(dot f (values (s+p))+G (s+p))+dot m s) else 0
  let A (b r x w : k) := weightedPhase c d (p 0) (p 2) (p 3) (f 0) (f 3) (m 0) (m 3) b r x w
  let L (b r w : k) := m 2+c*(b*w^2+r*(w+p 3)^2)
  let H (b r x w : k) := if selected (p 0) (p 3) V U (m 2/c) b r x w then ψ (A b r x w) else 0
  have point (b r x w z y : k) : I b r (SixOutputPureAxis.pack (x,w,z,y)) =
      if y=0 ∧ allowed (p 0) (p 3) V U b r x w then ψ (A b r x w)*ψ (L b r w*z) else 0 := by
    change (if (((values ![x,y,z,w]≠0 ∧ values (![x,y,z,w]+p)≠0) ∧ keep p ![x,y,z,w] b r) ∧
      b • values ![x,y,z,w]+r • values (![x,y,z,w]+p)= -plane V U) then
      ψ (b*G ![x,y,z,w]+r*(dot f (values (![x,y,z,w]+p))+G (![x,y,z,w]+p))+dot m ![x,y,z,w]) else 0) = _
    rw [if_congr (SixOutputPureAxis.hit p py V U b r x w z y) rfl rfl]
    split_ifs with yes
    · obtain ⟨rfl,_⟩ := yes
      rw [←ψ.map_add_eq_mul]
      apply congrArg ψ
      have phaseEq := SixOutputPureAxis.slicePhase p py f m r x w z
      change b*(0*z^2*w+c*z*w^2+d*w^3)+r*(dot f (values (![x,0,z,w]+p))+
        (0*(z+p 2)^2*(w+p 3)+c*(z+p 2)*(w+p 3)^2+d*(w+p 3)^3))+dot m ![x,0,z,w]=_
      dsimp only [A,L,weightedPhase]
      linear_combination phaseEq
    · rfl
  have ortho (b r w : k) : (∑ z : k,ψ (L b r w*z))=if L b r w=0 then q else 0 := by
    simpa only [q,mul_comm (L b r w),Nat.cast_ite,Nat.cast_zero] using
      AddChar.sum_mulShift (L b r w) (AddChar.IsPrimitive.of_ne_one nt)
  have line (b r x w : k) : (∑ z : k,∑ y : k,I b r (SixOutputPureAxis.pack (x,w,z,y)))=q*H b r x w := by
    have test : L b r w=0 ↔ b*w^2+r*(w+p 3)^2= -(m 2/c) := by
      dsimp [L]; rw [←neg_div,eq_div_iff nc]; constructor <;> intro e <;> linear_combination e
    by_cases keep : allowed (p 0) (p 3) V U b r x w
    · simp only [point,keep,and_true,sum_ite_eq',mem_univ,ite_true,←mul_sum,ortho,H,selected,true_and,test]
      split_ifs <;> simp [mul_comm]
    · simp [point,keep,H,selected]
  have slice (b r : k) : (∑ s : Vec k 4,I b r s)=q*∑ x : k,∑ w : k,H b r x w := by
    rw [←SixOutputPureAxis.pack.sum_comp]
    simp only [Fintype.sum_prod_type,line,←mul_sum]
  refine (normalPair_sumCoordinatesOnWhere F e {s | values s≠0} values G form ψ nt h l (keep p)).trans ?_
  simp only [Set.mem_ofPred_eq,v]
  change q⁻¹^2*q^6*(∑ b : k,∑ r : k,∑ s : Vec k 4,I b r s)=q^5*_
  simp_rw [slice,←mul_sum]
  rw [←mul_assoc]
  apply congrArg (·*∑ b : k,∑ r : k,∑ x : k,∑ w : k,H b r x w)
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end DimensionGrowth.SixOutputDoubleAxis
