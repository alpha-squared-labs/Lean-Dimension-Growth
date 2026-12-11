/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! The quadratic lifting identity for the classical Kloosterman sum.
The square of the base-field sum counts ordered pairs, and the lifted
sum counts an element together with its conjugate. Their trace and
norm fibres have combined size two, including at a repeated root. -/

public noncomputable section
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

private def traceNormPhase (ψ : AddChar k ℂ) (z a n : k) : ℂ :=
  if n = 0 then 0 else ψ (2*a*(1+z/n))

/-- Square and nonsquare dilates together have multiplicity two at every field value. -/
theorem squareAndNonsquare_sum (odd : ringChar k ≠ 2) (τ : k) (ns : ¬ IsSquare τ)
    (g : k → ℂ) : (∑ b : k, g (τ*b^2)) + (∑ b : k, g (b^2)) = 2*∑ v : k, g v := by
  have nonzero : τ ≠ 0 := fun h ↦ ns ⟨0,by simp [h]⟩
  have coeff : quadraticChar k τ = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ns
  have square (f : k → ℂ) :
      (∑ b : k, f (b^2)) = ∑ v : k, ((quadraticChar k v : ℂ)+1)*f v := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun b : k ↦ b^2) f]
    apply Finset.sum_congr rfl
    intro v _
    have h : ((Finset.univ.filter (fun b : k ↦ b^2=v)).card : ℤ)=quadraticChar k v+1 := by
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd v
    rw [Finset.sum_const,nsmul_eq_mul]
    congr 1
    exact_mod_cast h
  rw [square (fun v ↦ g (τ*v)),square g,← Equiv.sum_comp (Equiv.mulLeft₀ τ nonzero)
    (fun v ↦ ((quadraticChar k v : ℂ)+1)*g v),← Finset.sum_add_distrib]
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ τ nonzero) g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Equiv.mulLeft₀_apply,map_mul,coeff,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

private theorem sum_traceNormPhases (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (z : k) (nz : z ≠ 0) (two : (2:k) ≠ 0) :
    (∑ a : k, ∑ v : k, traceNormPhase ψ z a (a^2-v)) = Fintype.card k := by
  have shift (a : k) : (∑ v : k, traceNormPhase ψ z a (a^2-v)) =
      ∑ n : k, traceNormPhase ψ z a n := (Equiv.subLeft (a^2)).sum_comp _
  simp_rw [shift]
  rw [Finset.sum_comm]
  have orthog (n : k) : (∑ a : k, traceNormPhase ψ z a n) =
      if n = -z then (Fintype.card k : ℂ) else 0 := by
    by_cases hn : n = 0
    · subst n
      simp [traceNormPhase,nz]
    have coeff : 2*(1+z/n)=0 ↔ n = -z := by
      rw [mul_eq_zero,or_iff_right two]
      constructor
      · intro h
        field_simp [hn] at h
        linear_combination h
      · intro h
        subst n
        field_simp
        ring
    have charSum := AddChar.sum_mulShift (2*(1+z/n)) (AddChar.IsPrimitive.of_ne_one nontriv)
    simpa only [traceNormPhase,hn,ite_false,show ∀ a : k, 2*a*(1+z/n)=a*(2*(1+z/n)) by
      intro a; ring,coeff,Nat.cast_ite,Nat.cast_zero] using charSum
  simp [orthog]

/-- In odd characteristic sum and difference parametrize every ordered pair. -/
@[expose] def sumDifferenceEquiv (two : (2:k) ≠ 0) : k×k ≃ k×k where
  toFun p := (p.1+p.2,p.1-p.2)
  invFun p := ((p.1+p.2)/2,(p.1-p.2)/2)
  left_inv p := by ext <;> dsimp <;> field_simp <;> ring
  right_inv p := by ext <;> dsimp <;> field_simp <;> ring

private theorem kloosterman_squarePairs (ψ : AddChar k ℂ) (z : k) (two : (2:k) ≠ 0) :
    kloostermanSum ψ 1 z ^ 2 = ∑ a : k, ∑ b : k, traceNormPhase ψ z a (a^2-b^2) := by
  let f (x : k) := if x = 0 then 0 else ψ (x + z/x)
  let g (w : k×k) := f w.1 * f w.2
  have prod : (kloostermanSum ψ 1 z)^2 = ∑ w : k×k, g w := by
    simp only [kloostermanSum,one_mul,sq,g,f,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [prod,←(sumDifferenceEquiv two).sum_comp g,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change f (a+b)*f (a-b)=traceNormPhase ψ z a (a^2-b^2)
  have norm : a^2-b^2=(a+b)*(a-b) := by ring
  by_cases plus : a+b=0
  · simp [f,traceNormPhase,norm,plus]
  by_cases minus : a-b=0
  · simp [f,traceNormPhase,norm,minus]
  simp only [f,plus,minus,ite_false,traceNormPhase,norm,mul_ne_zero plus minus,
    ←AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

/-- Pullback of the additive character along the quadratic trace. -/
@[expose] def doubleRealChar {τ : k} (ψ : AddChar k ℂ) : AddChar (QuadraticAlgebra k τ 0) ℂ :=
  ψ.compAddMonoidHom
    { toFun := fun x ↦ 2*x.re
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add] }

private theorem kloosterman_quadraticPairs (ψ : AddChar k ℂ) (z τ : k)
    [Fact (¬ IsSquare τ)] [Fintype (QuadraticAlgebra k τ 0)] [DecidableEq (QuadraticAlgebra k τ 0)] :
    kloostermanSum (doubleRealChar (τ:=τ) ψ) 1 (algebraMap k _ z) =
      ∑ a : k, ∑ b : k, traceNormPhase ψ z a (a^2-τ*b^2) := by
  rw [kloostermanSum,←(QuadraticAlgebra.equivProd τ 0).symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let x : QuadraticAlgebra k τ 0 := ⟨a,b⟩
  have norm : x.norm=a^2-τ*b^2 := by
    simp [QuadraticAlgebra.norm_def,x,sq,mul_assoc]
  have van : x=0 ↔ a^2-τ*b^2=0 := by rw [←norm,QuadraticAlgebra.norm_eq_zero_iff_eq_zero]
  change (if x=0 then 0 else ψ (2*(1*x+algebraMap k _ z/x).re))=_
  simp only [traceNormPhase,van,one_mul]
  split_ifs
  · rfl
  · congr 1
    simp only [div_eq_mul_inv,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,mul_zero,
      zero_mul,add_zero,QuadraticAlgebra.inv_def,QuadraticAlgebra.re_smul,smul_eq_mul,
      QuadraticAlgebra.re_star,zero_mul,add_zero,norm]
    change 2*(a+z*((a^2-τ*b^2)⁻¹*a))=2*a*(1+z*(a^2-τ*b^2)⁻¹)
    ring

/-- Over a quadratic extension of an odd finite field, the lifted
Kloosterman sum satisfies the exact degree-two recurrence. The data
record the field size and the two nontrivial inputs for iteration. -/
theorem kloosterman_quadraticLift (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (z : k) (nz : z ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (ψ' : AddChar E ℂ) (z' : E),
      ringChar E=ringChar k ∧ Fintype.card E=(Fintype.card k)^2 ∧ ψ'≠1 ∧ z'≠0 ∧
      kloostermanSum ψ' 1 z' + (kloostermanSum ψ 1 z)^2 = 2*(Fintype.card k : ℂ) := by
  obtain ⟨τ,ns⟩ := FiniteField.exists_nonsquare (F:=k) odd
  let _ : Fact (¬ IsSquare τ) := ⟨ns⟩
  let E := QuadraticAlgebra k τ 0
  let e := QuadraticAlgebra.equivProd τ 0
  let _ : Fintype E := Fintype.ofEquiv (k×k) e.symm
  let _ : DecidableEq E := Classical.decEq E
  have two : (2:k) ≠ 0 := Ring.two_ne_zero odd
  have nt' : doubleRealChar (τ:=τ) ψ ≠ 1 := by
    intro one
    apply nt
    ext a
    have value := DFunLike.congr_fun one (⟨a/2,0⟩ : E)
    change ψ (2*(a/2))=1 at value
    rwa [show 2*(a/2)=a by field_simp] at value
  refine ⟨E,inferInstance,inferInstance,inferInstance,doubleRealChar ψ,algebraMap k E z,
    (Algebra.ringChar_eq k E).symm,?_,nt',(algebraMap k E).injective.ne nz,?_⟩
  · rw [Fintype.card_congr e,Fintype.card_prod,sq]
  · rw [kloosterman_quadraticPairs,kloosterman_squarePairs ψ z two,←Finset.sum_add_distrib]
    calc
      _ = ∑ a : k, 2*∑ v : k, traceNormPhase ψ z a (a^2-v) :=
        Finset.sum_congr rfl fun a _ ↦ squareAndNonsquare_sum odd τ ns (fun v ↦ traceNormPhase ψ z a (a^2-v))
      _ = _ := by rw [←Finset.mul_sum,sum_traceNormPhases ψ nt z nz two]

end DimensionGrowth
