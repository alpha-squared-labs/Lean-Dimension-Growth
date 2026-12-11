/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollDirectrixQuadraticTests
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Division

/-! Polynomial inversion on the cubic scroll. On its parametrization
`(z,ab,ac,b²,bc,c²)`, the quotient by the first square has weight two,
hence is a linear function of the vertex variables and the six ternary
quadratic monomials. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {v n : ℕ}

def veroneseWeight : (Fin v ⊕ Fin 3) → ℕ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)

def veroneseProducts {R : Type*} [CommSemiring R] (a b c : R) : Vec R 6 := ![a^2,a*b,a*c,b^2,b*c,c^2]

private theorem weight_positive (i : Fin v ⊕ Fin 3) : 0<veroneseWeight i := by
  cases i <;> simp [veroneseWeight]

private theorem exponent_zero {e : (Fin v ⊕ Fin 3) →₀ ℕ}
    (hz : Finsupp.weight veroneseWeight e=0) : e=0 := by
  ext i
  have bound := Finsupp.le_weight veroneseWeight (Nat.ne_zero_of_lt (weight_positive i)) e
  exact Nat.eq_zero_of_le_zero (hz ▸ bound)

private theorem exponent_two {e : (Fin v ⊕ Fin 3) →₀ ℕ} (h : Finsupp.weight veroneseWeight e=2) :
    (∃ i : Fin v,e=Finsupp.single (.inl i) 1) ∨
      ∃ i j : Fin 3,e=Finsupp.single (.inr i) 1+Finsupp.single (.inr j) 1 := by
  classical
  have ne : e≠0 := by rintro rfl; simp at h
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp ne
  change e i≠0 at hi
  have d := Finsupp.weight_sub_single_add (w:=veroneseWeight) hi
  have add := Finsupp.sub_add_single_one_cancel hi
  cases i with
  | inl i =>
    have z := exponent_zero (e:=e-Finsupp.single (.inl i) 1) (by change _+2=_ at d;omega)
    exact Or.inl ⟨i,by simpa only [z,zero_add] using add.symm⟩
  | inr i =>
    let f := e-Finsupp.single (.inr i) 1
    have df : Finsupp.weight veroneseWeight f=1 := by change Finsupp.weight _ f+1=_ at d;omega
    have nf : f≠0 := by intro z; simp [z] at df
    obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp nf
    change f j≠0 at hj
    have g := Finsupp.weight_sub_single_add (w:=veroneseWeight) hj
    cases j with
    | inl j => change _+2=_ at g;omega
    | inr j =>
      have z := exponent_zero (e:=f-Finsupp.single (.inr j) 1) (by change _+1=_ at g;omega)
      have single : f=Finsupp.single (.inr j) 1 := by
        simpa only [z,zero_add] using (Finsupp.sub_add_single_one_cancel hj).symm
      exact Or.inr ⟨j,i,by simpa only [←single] using add.symm⟩

private def pairIndex : Fin 3 → Fin 3 → Fin 6 := ![![0,1,2],![1,3,4],![2,4,5]]

private theorem pairIndex_eval (a b c : k) (i j : Fin 3) :
    ![a,b,c] i * ![a,b,c] j=veroneseProducts a b c (pairIndex i j) := by
  fin_cases i <;> fin_cases j <;> simp [pairIndex,veroneseProducts,pow_two,mul_comm]

/-- The degree-two weighted piece is the full dual of the enlarged
Veronese coordinate space on points. -/
theorem weightTwo_linear {P : MvPolynomial (Fin v ⊕ Fin 3) k}
    (hom : P.IsWeightedHomogeneous veroneseWeight 2) :
    ∃ f : (Vec k v × Vec k 6) →ₗ[k] k, ∀ z a b c,
      eval (Sum.elim z ![a,b,c]) P=f (z,veroneseProducts a b c) := by
  induction hom using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add P Q hP hQ ihP ihQ =>
    obtain ⟨f,hf⟩ := ihP
    obtain ⟨g,hg⟩ := ihQ
    exact ⟨f+g,fun z a b c ↦ by simp [hf,hg]⟩
  | monomial e l degree =>
    rcases exponent_two degree with ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · refine ⟨l • ((LinearMap.proj i).comp (LinearMap.fst k _ _)),fun z a b c ↦ ?_⟩
      simp [eval_monomial]
    · refine ⟨l • ((LinearMap.proj (pairIndex i j)).comp (LinearMap.snd k _ _)),fun z a b c ↦ ?_⟩
      rw [monomial_add_single]
      simp [eval_monomial,mul_assoc,pairIndex_eval]

theorem weighted_substitution {σ τ : Type*} [Fintype σ] (w : τ → ℕ) (Q : MvPolynomial σ k)
    {d e : ℕ} (hom : Q.IsHomogeneous d) (Y : σ → MvPolynomial τ k)
    (degrees : ∀ i,(Y i).IsWeightedHomogeneous w e) : (aeval Y Q).IsWeightedHomogeneous w (d*e) := by
  classical
  rw [Q.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro f hf
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  apply IsWeightedHomogeneous.C_mul
  have total : (∑ i,f i)=d := by
    rw [←Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hom (mem_support_iff.mp hf)
  rw [←total,Finset.sum_mul]
  exact IsWeightedHomogeneous.prod _ _ (fun i ↦ f i*e) (fun i _ ↦ (degrees i).pow _)

/-- Coprimeness of the two independent square coordinates cancels the first
denominator in the ordinary polynomial ring. The resulting numerator has
a linear extension to the original Veronese coordinate space. -/
theorem squareCross_linear {P Q : MvPolynomial (Fin v ⊕ Fin 3) k}
    (hom : P.IsWeightedHomogeneous veroneseWeight 4)
    (cross : P*(X (.inr 2))^2=Q*(X (.inr 1))^2) :
    ∃ f : (Vec k v × Vec k 6) →ₗ[k] k, ∀ z a b c,
      eval (Sum.elim z ![a,b,c]) P=b^2*f (z,veroneseProducts a b c) := by
  classical
  let B : MvPolynomial (Fin v ⊕ Fin 3) k := X (.inr 1)
  let C' : MvPolynomial (Fin v ⊕ Fin 3) k := X (.inr 2)
  have prime : Prime B := prime_X
  have nd : ¬B∣C'^2 := fun dvd ↦ (by decide : (1:Fin 3)≠2)
    (Sum.inr.inj (X_dvd_X.mp (prime.dvd_of_dvd_pow dvd)))
  have div : B^2∣C'^2*P := by rw [mul_comm]; exact ⟨Q,cross.trans (mul_comm ..)⟩
  obtain ⟨H,fac⟩ := prime.pow_dvd_of_dvd_mul_left 2 nd div
  let H' := weightedHomogeneousComponent veroneseWeight 2 H
  have hb : (B^2).IsWeightedHomogeneous veroneseWeight 2 :=
    (isWeightedHomogeneous_X (R:=k) veroneseWeight (.inr 1)).pow 2
  have factor : P=H'*B^2 := by
    have h := congrArg (weightedHomogeneousComponent veroneseWeight 4) (fac.trans (mul_comm ..))
    rw [weightedHomogeneousComponent_eq_self hom,
      weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hb (by decide : 2≤4)] at h
    exact h
  obtain ⟨f,hf⟩ := weightTwo_linear (P:=H') (weightedHomogeneousComponent_mem ..)
  exact ⟨f,fun z a b c ↦ by rw [factor,map_mul,map_pow,hf]; simp [B,mul_comm]⟩

end DimensionGrowth.ScrollBlocks
