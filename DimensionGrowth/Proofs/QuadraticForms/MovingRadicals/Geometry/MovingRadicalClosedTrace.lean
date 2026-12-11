/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalClosedInverse
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilStationaryTwists
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The extension trace on the inverse graph is the original signed
plane sum, over precisely the retained finite-field normal coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] [Fintype k] {p c : ℕ}

theorem closedNormalTwists_trace (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4))
    (H : Fin c → Poly k (p+4)) (ψ : AddChar k ℂ) (z : Vec k p) (w : Vec k 2) (nz : eval z L≠0) :
    let x (t : Vec k 2) := Fin.append t ![(eval z L)⁻¹,(eval t D)⁻¹]
    extensionSum (closedNormalTwists L D M V H).family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=
      ∑ t : Vec k 2,if eval t D≠0 ∧ eval (Fin.append z (x t)) M≠0 ∧ (∀ i,eval (Fin.append z (x t)) (H i)=0) then
        (quadraticChar k (eval t D):ℂ)*ψ (eval (Fin.append z (x t)) V+dot w t) else 0 := by
  intro x
  let T := closedNormalTwists L D M V H
  let ι := algebraMap k (Alg k)
  have ev {s} (r : Vec k s) (P : Poly k s) : eval (extendVec ι r) (geometric P)=ι (eval r P) :=
    (MvPolynomial.map_eval ι r P).symm
  have mask (t v : Vec k 2) : geomGrid (T.domain (extendVec (algebraMap k (Alg k)) z)) (Fin.append t v) ↔
      eval z L*v 0=1 ∧ eval t D*v 1=1 ∧ eval (Fin.append z (Fin.append t v)) M≠0 ∧ ∀ i,eval (Fin.append z (Fin.append t v)) (H i)=0 := by
    have head : front (m:=2) (n:=2) (extendVec ι (Fin.append t v))=extendVec ι t :=
      funext fun i ↦ congrArg ι (Fin.append_left t v i)
    change ((_ * _=1 ∧ eval (front (m:=2) (n:=2) _) _ * _=1 ∧ eval _ (geometric M)≠0) ∧ ∀ i,eval _ (geometric (H i))=0) ↔ _
    rw [head,←mapAppend]
    dsimp only [ι] at ev ⊢
    simp only [ev]
    change ((ι (eval z L)*ι (v 0)=1 ∧ ι (eval t D)*ι (v 1)=1 ∧ ι _≠0) ∧ ∀ i,ι _=0) ↔ _
    simp only [←map_mul,map_eq_one_iff _ ι.injective,map_ne_zero_iff _ ι.injective,map_eq_zero_iff _ ι.injective,and_assoc]

  have unit (t v : Vec k 2) : eval (Fin.append z (Fin.append t v)) T.unit=eval t D := by
    simp [T,closedNormalTwists,normalInverseTwists,eval_rename,Function.comp_def,-Fin.natAdd_eq_addNat]
  have coord (t v : Vec k 2) : (fun i ↦ eval (Fin.append z (Fin.append t v)) (T.outputs i))=t := by
    funext i; simp [T,closedNormalTwists,normalInverseTwists,-Fin.natAdd_eq_addNat]
  rw [polynomialTwists_weightedTrace,←(Fin.appendEquiv (α:=k) 2 2).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl; intro t _
  have app (v : Vec k 2) : (Fin.appendEquiv (α:=k) 2 2) (t,v)=Fin.append t v := rfl
  simp only [app,show closedNormalTwists L D M V H=T from rfl,mask,unit,coord]
  by_cases nd : eval t D≠0
  · let v : Vec k 2 := ![(eval z L)⁻¹,(eval t D)⁻¹]
    rw [sum_eq_single v]
    · simp [v,x,nd,nz,T,closedNormalTwists,normalInverseTwists]
    · intro c _ ne
      split_ifs with tests
      · have left : c 0=(eval z L)⁻¹ := mul_left_cancel₀ nz (tests.1.trans (mul_inv_cancel₀ nz).symm)
        have right : c 1=(eval t D)⁻¹ := mul_left_cancel₀ nd (tests.2.1.trans (mul_inv_cancel₀ nd).symm)
        exact (ne (funext fun i ↦ by fin_cases i <;> assumption)).elim
      · rfl
    · simp
  · simp [not_ne_iff.mp nd]

end DimensionGrowth.MovingRadical
