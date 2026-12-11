/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.MinimalCurveCoordinates
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Projection from all coordinate marks except two. Clearing the
pencil denominators gives a basis of binary forms in the original degree.
Independence follows by evaluating the coordinate functions at the marks. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.MinimalCurve

variable {k : Type} [Field k] {m : ℕ}

/-- On the complement of one explicit nonzero denominator, a curve with
the minimal quadratic Hilbert function is parametrized by a basis of
binary forms of degree `m+1`. The identity holds even at denominator zero. -/
theorem binaryFormFrame (I : Ideal (Poly k ((m+1)+1))) [I.IsPrime]
    (axes : ∀ i, Pi.single i 1∈zeroLocus k I) (size : hilbertFunction I 2=2*(m+1)+1) :
    ∃ (B : Basis (Fin ((m+1)+1)) k (homogeneousSubmodule (Fin 2) k (m+1))) (D : Poly k ((m+1)+1)),
      D∉I ∧ ∀ x∈zeroLocus k I, ∀ i, eval ![x 0,x (0 : Fin (m+1)).succ] (B i).val=eval x D*x i := by
  classical
  let R := Poly k ((m+1)+1) ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  let z (i) := q (X i)
  let p := (0 : Fin (m+1)).succ
  choose a b row using (fun j : Fin m ↦ multiplicationPencil I axes size 0 j.succ (Fin.succ_ne_zero j).symm)
  let s : Poly k 2 := X 0
  let t : Poly k 2 := X 1
  let h (j : Fin m) := t-C (b j)*s
  let prod := ∏ j,h j
  let g : Fin ((m+1)+1) → Poly k 2 := Fin.cons (s*prod) (Fin.cons (t*prod)
    (fun j ↦ C (a j)*s*t*∏ l∈Finset.univ.erase j,h l))
  let lifted : Poly k 2 →ₐ[k] Poly k ((m+1)+1) := aeval ![X 0,X p]
  let Φ := q.comp lifted
  let D := lifted prod
  have sh : s.IsHomogeneous 1 := isHomogeneous_X k _
  have th : t.IsHomogeneous 1 := isHomogeneous_X k _
  have hh (j) : (h j).IsHomogeneous 1 := th.sub (sh.C_mul _)
  have ph (U : Finset (Fin m)) : (∏ j∈U,h j).IsHomogeneous U.card := by
    simpa using IsHomogeneous.prod U h (fun _ ↦ 1) (fun j _ ↦ hh j)
  have gh (i) : (g i).IsHomogeneous (m+1) := by
    cases i using Fin.cases with
    | zero => simpa only [g,Fin.cons_zero,prod,Finset.card_univ,Fintype.card_fin,Nat.add_comm 1] using sh.mul (ph Finset.univ)
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa only [g,Fin.cons_succ,Fin.cons_zero,prod,Finset.card_univ,Fintype.card_fin,Nat.add_comm 1] using th.mul (ph Finset.univ)
      | succ j =>
        have size' := Finset.card_erase_add_one (Finset.mem_univ j)
        rw [Finset.card_univ,Fintype.card_fin] at size'
        change (C (a j)*s*t*∏ l∈Finset.univ.erase j,h l).IsHomogeneous (m+1)
        rw [←show 1+1+(Finset.univ.erase j).card=m+1 by omega]
        exact ((sh.C_mul _).mul th).mul (ph _)
  have φs : Φ s=z 0 := by simp [Φ,lifted,z,s]
  have φt : Φ t=z p := by simp [Φ,lifted,z,t]
  have φC (c : k) : Φ (C c)=algebraMap k R c := Φ.commutes c
  have φh (j) : Φ (h j)=z p-algebraMap k R (b j)*z 0 := by simp only [h,map_sub,map_mul,φs,φt,φC]
  let ev (i : Fin ((m+1)+1)) : R →ₐ[k] k := Ideal.Quotient.liftₐ I (aeval (Pi.single i (1:k))) (fun f hf ↦ axes i f hf)
  have ez (i j) : ev i (z j) = if j=i then 1 else 0 := by change aeval (Pi.single i (1:k)) (X j)=_; simp [Pi.single_apply]
  have nD : Φ prod ≠0 := by
    intro zero
    have v := congrArg (ev p) zero
    change ev p (Φ (∏ j,h j)) = ev p 0 at v
    simp [φh,ez,show (0:Fin ((m+1)+1))≠p from (Fin.succ_ne_zero _).symm] at v
  have rows (j : Fin m) : z j.succ.succ * Φ (h j) = algebraMap k R (a j)*z 0*z p := by
    have eq := row j
    change z p*z j.succ.succ=z 0*((a j) • z p+(b j) • z j.succ.succ) at eq
    rw [φh]
    have sc (c : k) (i : Fin ((m+1)+1)) : c • z i=algebraMap k R c*z i := by
      calc
        _ = q (c • X i) := (map_smul q c (X i)).symm
        _ = _ := by rw [smul_eq_C_mul,map_mul]; exact congrArg (· * z i) (q.commutes c)
    rw [sc,sc] at eq
    linear_combination eq
  have values (i) : Φ (g i)=Φ prod*z i := by
    cases i using Fin.cases with
    | zero => change Φ (s*prod)=_; rw [map_mul,φs,mul_comm]
    | succ i =>
      cases i using Fin.cases with
      | zero => change Φ (t*prod)=_; rw [map_mul,φt,mul_comm]
      | succ j =>
        change Φ (C (a j)*s*t*∏ l∈Finset.univ.erase j,h l)=Φ (∏ l,h l)*_
        rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        simp only [map_mul,φs,φt,φC]
        change algebraMap k R (a j)*z 0*z p * Φ _ = Φ _ * Φ (h j)*z j.succ.succ
        rw [←rows j]; ring
  let G (i) : homogeneousSubmodule (Fin 2) k (m+1) := ⟨g i,gh i⟩
  have ind : LinearIndependent k G := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    have eq := congrArg Φ (congrArg Subtype.val rel)
    change Φ ((∑ j, c j • G j : homogeneousSubmodule (Fin 2) k (m+1)) : Poly k 2)=Φ 0 at eq
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,G,map_sum,map_smul,values,←mul_smul_comm,←Finset.mul_sum,map_zero] at eq
    have v := congrArg (ev i) ((mul_eq_zero.mp eq).resolve_left nD)
    simpa only [map_sum,map_smul,ez,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero] using v
  let B := basisOfLinearIndependentOfCardEqFinrank' G ind ((Fintype.card_fin _).trans (TauCeti.finrank_homogeneousSubmodule_fin_two k _).symm)
  refine ⟨B,D,fun mem ↦ nD (Ideal.Quotient.eq_zero_iff_mem.mpr mem),fun x hx i ↦ ?_⟩
  have recover : eval x (lifted (g i))=eval ![x 0,x p] (g i) := by
    change aeval x (aeval _ (g i))=_
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    ext j; fin_cases j <;> simp
  let f := Ideal.Quotient.liftₐ I (aeval (R:=k) x) (fun u hu ↦ hx u hu)
  have result := congrArg f (values i)
  change f (q (lifted (g i))) = f (Φ prod*z i) at result
  rw [map_mul] at result
  have comp (u : Poly k ((m+1)+1)) : f (q u)=eval x u := rfl
  change f (q (lifted (g i))) = f (q D)*f (q (X i)) at result
  rw [comp,comp,comp,eval_X] at result
  rw [recover] at result
  simpa only [B,coe_basisOfLinearIndependentOfCardEqFinrank',G] using result

end DimensionGrowth.MinimalCurve
