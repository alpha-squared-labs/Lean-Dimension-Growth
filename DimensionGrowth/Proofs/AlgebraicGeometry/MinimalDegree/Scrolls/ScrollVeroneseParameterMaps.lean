/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollDirectrixVeroneseWeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! Linear maps on the vertex and the six Veronese products give polynomial
maps on the parameter space. Their coordinate functions all have weight two. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {n v : ℕ}

abbrev VeroneseParam (k : Type) (v : ℕ) [Field k] := MvPolynomial (Fin v ⊕ Fin 3) k

private def productsPoly (v : ℕ) (k : Type) [Field k] : Vec (VeroneseParam k v) 6 :=
  veroneseProducts (X (.inr 0)) (X (.inr 1)) (X (.inr 2))

/-- Polynomial coordinates for a linear image of the vertex and the six
quadratic products. -/
def veroneseParamMap (J : (Vec k v × Vec k 6) →ₗ[k] Vec k n) (i : Fin n) : VeroneseParam k v :=
  (∑ j : Fin v,C (J (Pi.single j 1,0) i)*X (.inl j))+
    ∑ j : Fin 6,C (J (0,Pi.single j 1) i)*veroneseProducts (X (.inr 0)) (X (.inr 1)) (X (.inr 2)) j

theorem veroneseParamMap_value (J : (Vec k v × Vec k 6) →ₗ[k] Vec k n)
    (z : Vec k v) (a b c : k) (i : Fin n) :
    eval (Sum.elim z ![a,b,c]) (veroneseParamMap J i)=J (z,veroneseProducts a b c) i := by
  classical
  let h := veroneseProducts a b c
  have test (j : Fin 6) : eval (Sum.elim z ![a,b,c]) (productsPoly v k j)=h j := by
    fin_cases j <;> simp [productsPoly,h,veroneseProducts]
  have dec : (∑ j : Fin v,z j • (Pi.single j 1,(0 : Vec k 6)))+
      (∑ j : Fin 6,h j • ((0 : Vec k v),Pi.single j 1))=(z,h) := by
    have split {m : ℕ} (w : Vec k m) : ∑ j : Fin m,w j • Pi.single j (1:k)=w := by
      ext j; simp [Pi.single_apply,mul_ite]
    have e₁ := congrArg (LinearMap.inl k (Vec k v) (Vec k 6)) (split z)
    have e₂ := congrArg (LinearMap.inr k (Vec k v) (Vec k 6)) (split h)
    rw [map_sum] at e₁ e₂
    simp only [map_smul,LinearMap.inl_apply,LinearMap.inr_apply] at e₁ e₂
    rw [e₁,e₂]
    simp
  change eval _ ((∑ j:Fin v,_) + ∑ j:Fin 6,C _*productsPoly v k j)=J (z,h) i
  simp only [map_add,map_sum,map_mul,eval_X,eval_C,Sum.elim_inl,test]
  rw [←dec,map_add,map_sum,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem veroneseParamMap_weighted (J : (Vec k v × Vec k 6) →ₗ[k] Vec k n) (i : Fin n) :
    (veroneseParamMap J i).IsWeightedHomogeneous veroneseWeight 2 := by
  apply IsWeightedHomogeneous.add
  · exact IsWeightedHomogeneous.sum _ _ _ fun j _ ↦ (isWeightedHomogeneous_X (R:=k) veroneseWeight (.inl j)).C_mul _
  · apply IsWeightedHomogeneous.sum
    intro j _
    apply IsWeightedHomogeneous.C_mul
    have A (e : Fin 3) : (X (.inr e) : VeroneseParam k v).IsWeightedHomogeneous veroneseWeight 1 :=
      isWeightedHomogeneous_X (R:=k) _ _
    fin_cases j
    · exact (A 0).pow 2
    · exact (A 0).mul (A 1)
    · exact (A 0).mul (A 2)
    · exact (A 1).pow 2
    · exact (A 1).mul (A 2)
    · exact (A 2).pow 2

theorem eval_veroneseParamMap (J : (Vec k v × Vec k 6) →ₗ[k] Vec k n) (P : Poly k n)
    (z : Vec k v) (a b c : k) :
    eval (Sum.elim z ![a,b,c]) (aeval (veroneseParamMap J) P)=eval (J (z,veroneseProducts a b c)) P := by
  change aeval _ (aeval _ _)=aeval _ _
  rw [comp_aeval_apply]
  have eq : (fun i ↦ aeval (Sum.elim z ![a,b,c]) (veroneseParamMap J i))=J (z,veroneseProducts a b c) :=
    _root_.funext (veroneseParamMap_value J z a b c)
  rw [eq]

theorem veroneseParam_ext [Infinite k] {P Q : VeroneseParam k v}
    (h : ∀ z : Vec k v, ∀ a b c : k, eval (Sum.elim z ![a,b,c]) P=eval (Sum.elim z ![a,b,c]) Q) : P=Q := by
  apply MvPolynomial.funext
  intro y
  let A (i : Fin 3) := y (.inr i)
  have eq : Sum.elim (fun i ↦ y (.inl i)) ![A 0,A 1,A 2]=y := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => fin_cases j <;> rfl
  simpa only [eq] using h (fun i ↦ y (.inl i)) (A 0) (A 1) (A 2)

/-- The chart in which the first long-block square is nonzero is dense
in every parametrized Veronese image, also at the vertex. -/
theorem veroneseParam_vanishing [Infinite k] (J : (Vec k v × Vec k 6) →ₗ[k] Vec k n) (P : Poly k n)
    (van : ∀ z a b c, b≠0 → eval (J (z,veroneseProducts a b c)) P=0)
    (z : Vec k v) (a b c : k) : eval (J (z,veroneseProducts a b c)) P=0 := by
  let Q := aeval (veroneseParamMap J) P
  have eq : Q*(X (.inr 1))=0 := by
    apply veroneseParam_ext
    intro w x y t
    by_cases e : y=0
    · simp [e]
    · rw [map_mul,show eval (Sum.elim w ![x,y,t]) Q=0 from
        (eval_veroneseParamMap J P w x y t).trans (van w x y t e),zero_mul,map_zero]
  have zero := (mul_eq_zero.mp eq).resolve_right (X_ne_zero _)
  rw [←eval_veroneseParamMap J P z a b c]
  exact (congrArg (eval (Sum.elim z ![a,b,c])) zero).trans (map_zero _)

end DimensionGrowth.ScrollBlocks
