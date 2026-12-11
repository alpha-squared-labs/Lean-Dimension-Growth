/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Extract the six coefficients of the binary block in its original
parameters. Their exceptional polynomial defines a proper intersection
in the original coordinates when it is nonzero. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {m : ℕ}

private def parameterExponent (σ : Equiv.Perm (Fin (m+2))) (e : Fin (m+2) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ e (σ (j.castAdd 2)))

private theorem conicExponent_pair (a b : ℕ) (low : a+b ≤ 2) :
    ∃! i : Fin 6, a = conicExponent i 0 ∧ b = conicExponent i 1 := by
  have unique (i j : Fin 6) (h : conicExponent i 0 = conicExponent j 0)
      (h' : conicExponent i 1 = conicExponent j 1) : i = j := by
    fin_cases i <;> fin_cases j <;> simp [conicExponent] at h h' ⊢
  have ex : ∃ i : Fin 6, a = conicExponent i 0 ∧ b = conicExponent i 1 := by
    have aa : a ≤ 2 := by omega
    have bb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> simp [Fin.exists_fin_succ,conicExponent] at low ⊢
  obtain ⟨i,h⟩ := ex
  exact ⟨i,h,fun j hj ↦ unique j i (hj.1.symm.trans h.1) (hj.2.symm.trans h.2)⟩

theorem cubicBinaryBlock_coefficients {k : Type} [Field k] (G : Poly k (m+2)) (σ : Equiv.Perm (Fin (m+2)))
    (deg : G.totalDegree ≤ 3) (binary : ∀ e ∈ G.support, e (σ (binaryFirstIndex m))+e (σ (binarySecondIndex m)) ≤ 2) :
    ∃ q : Vec (Poly k m) 6, (∀ i, (q i).totalDegree ≤ 3) ∧
      (G.IsHomogeneous 3 → ∀ i, (q i).IsHomogeneous (3-(conicExponent i).degree)) ∧
      ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))) := by
  classical
  let index (e : Fin (m+2) →₀ ℕ) (i : Fin 6) :=
    e (σ (binaryFirstIndex m)) = conicExponent i 0 ∧ e (σ (binarySecondIndex m)) = conicExponent i 1
  let term (e : Fin (m+2) →₀ ℕ) := monomial (parameterExponent σ e) (G.coeff e)
  let q (i : Fin 6) := ∑ e ∈ G.support, if index e i then term e else 0
  have smaller (e : Fin (m+2) →₀ ℕ) : (∑ i : Fin m, e (σ (i.castAdd 2))) ≤ ∑ j, e j := by
    rw [← Equiv.sum_comp σ (fun j ↦ e j),Fin.sum_univ_add (a := m) (b := 2)]
    exact Nat.le_add_right ..
  have dTerm (e) (he : e ∈ G.support) : (term e).totalDegree ≤ 3 := by
    have all : (∑ j, e j) ≤ 3 := by
      simpa only [Finsupp.sum_fintype e (fun _ j ↦ j) (fun _ ↦ rfl)] using ((le_totalDegree he).trans deg)
    refine (totalDegree_monomial_le ..).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact (smaller e).trans all
  refine ⟨q,fun i ↦ totalDegree_finsetSum_le (fun e he ↦ by
    split_ifs
    · exact dTerm e he
    · simp),?_,?_⟩
  · intro hom i
    apply IsHomogeneous.sum
    intro e he
    split_ifs with h
    · apply isHomogeneous_monomial
      have tot : (∑ j, e j) = 3 := by
        rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
        exact hom (mem_support_iff.mp he)
      rw [← Equiv.sum_comp σ (fun j ↦ e j),Fin.sum_univ_add (a := m) (b := 2),Fin.sum_univ_two] at tot
      have tails : e (σ (binaryFirstIndex m)) + e (σ (binarySecondIndex m)) = (conicExponent i).degree := by
        rw [h.1,h.2,Finsupp.degree_eq_sum,Fin.sum_univ_two]
      change (∑ j : Fin m, e (σ (j.castAdd 2))) + (e (σ (binaryFirstIndex m)) + e (σ (binarySecondIndex m))) = 3 at tot
      rw [Finsupp.degree_eq_sum]
      change (∑ j : Fin m, e (σ (j.castAdd 2))) = _
      omega
    · exact isHomogeneous_zero _ _ _
  intro x
  let z := binaryBlockBase σ x
  let a := x (σ (binaryFirstIndex m))
  let b := x (σ (binarySecondIndex m))
  let factor (i : Fin 6) := a^(conicExponent i 0)*b^(conicExponent i 1)
  have evaluate (e) (he : e ∈ G.support) : eval x (monomial e (G.coeff e)) =
      ∑ i : Fin 6, eval z (if index e i then term e else 0)*factor i := by
    obtain ⟨j,hj,unique⟩ := conicExponent_pair _ _ (binary e he)
    rw [Finset.sum_eq_single j]
    · simp only [show index e j from hj,ite_true]
      simp only [term,eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [← Equiv.prod_comp σ (fun i ↦ x i^(e i)),Fin.prod_univ_add (a := m) (b := 2),Fin.prod_univ_two]
      simp only [factor,← hj.1,← hj.2]
      change _ = (G.coeff e * ∏ i : Fin m, x (σ (i.castAdd 2))^e (σ (i.castAdd 2)))*(a^e (σ (binaryFirstIndex m))*b^e (σ (binarySecondIndex m)))
      dsimp [a,b]
      ring
    · intro i _ ne
      simp [show ¬ index e i from fun hi ↦ ne (unique i hi)]
    · simp
  calc
    eval x G = ∑ e ∈ G.support, eval x (monomial e (G.coeff e)) := by
      rw [← map_sum,G.as_sum.symm]
    _ = ∑ e ∈ G.support, ∑ i : Fin 6, eval z (if index e i then term e else 0)*factor i :=
      Finset.sum_congr rfl evaluate
    _ = ∑ i : Fin 6, eval z (q i)*factor i := by
      rw [Finset.sum_comm]
      simp only [q,map_sum,Finset.sum_mul]
    _ = _ := by simp [Fin.sum_univ_succ,factor,conicExponent,affineBinaryValue,a,b,z]; ring

theorem cubicBinaryBlockModel {k : Type} [Field k] (G : Poly k (m+2)) (σ : Equiv.Perm (Fin (m+2)))
    (deg : G.totalDegree ≤ 3) (binary : ∀ e ∈ G.support, e (σ (binaryFirstIndex m))+e (σ (binarySecondIndex m)) ≤ 2) :
    ∃ q : Vec (Poly k m) 6, (∀ i, (q i).totalDegree ≤ 3) ∧
      ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))) := by
  obtain ⟨q,degree,_,values⟩ := cubicBinaryBlock_coefficients G σ deg binary
  exact ⟨q,degree,values⟩

theorem binaryBlock_polynomial {k : Type} [Field k] [Infinite k] {G : Poly k (m+2)}
    {σ : Equiv.Perm (Fin (m+2))} {q : Vec (Poly k m) 6}
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m)))) :
    G = affineBinaryValue (fun i ↦ rename (fun j : Fin m ↦ σ (j.castAdd 2)) (q i)) (X (σ (binaryFirstIndex m))) (X (σ (binarySecondIndex m))) := by
  apply MvPolynomial.funext
  intro x
  have base (i) : eval x (rename (fun j : Fin m ↦ σ (j.castAdd 2)) (q i)) =
      eval (binaryBlockBase σ x) (q i) := eval_rename ..
  rw [values]
  simp only [affineBinaryValue,map_add,map_mul,map_pow,base,eval_X]

/-- The leading square cannot disappear in the parameter expansion of a
cubic of degree two in the first binary coordinate. -/
theorem binaryBlock_square_ne_zero {k : Type} [Field k] [Infinite k] {G : Poly k (m+2)}
    {σ : Equiv.Perm (Fin (m+2))} {q : Vec (Poly k m) 6}
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (degree : G.degreeOf (σ (binaryFirstIndex m)) = 2) : q 0 ≠ 0 := by
  intro zero
  let rows (j : Fin m) := σ (j.castAdd 2)
  let Q (i : Fin 6) := rename rows (q i)
  let x : Poly k (m+2) := X (σ (binaryFirstIndex m))
  let y : Poly k (m+2) := X (σ (binarySecondIndex m))
  have miss (i) : (Q i).degreeOf (σ (binaryFirstIndex m)) = 0 := by
    by_contra h
    obtain ⟨j,_,eq⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
    have v := congrArg Fin.val (σ.injective eq)
    change j.val = m+0 at v
    omega
  have diff : σ (binaryFirstIndex m) ≠ σ (binarySecondIndex m) := σ.injective.ne ((Fin.natAdd_injective 2 m).ne (by decide : (0:Fin 2) ≠ 1))
  have add {p r : Poly k (m+2)} {n : ℕ} (hp : p.degreeOf (σ (binaryFirstIndex m)) ≤ n) (hr : r.degreeOf (σ (binaryFirstIndex m)) ≤ n) :
      (p+r).degreeOf (σ (binaryFirstIndex m)) ≤ n := (degreeOf_add_le ..).trans (max_le hp hr)
  have constDeg : (Q 2*y^2 + Q 4*y + Q 5).degreeOf (σ (binaryFirstIndex m)) ≤ 0 := by
    apply add (add ?_ ?_) (miss 5).le
    · exact (degreeOf_mul_X_pow_of_ne (p := Q 2) 2 diff).le.trans (miss 2).le
    · exact (degreeOf_mul_X_of_ne _ diff).le.trans (miss 4).le
  have linearDeg : (Q 1*y+Q 3).degreeOf (σ (binaryFirstIndex m)) ≤ 0 :=
    add ((degreeOf_mul_X_of_ne _ diff).le.trans (miss 1).le) (miss 3).le
  have form : G = (Q 1*y+Q 3)*x + (Q 2*y^2+Q 4*y+Q 5) := by
    have eq : G = affineBinaryValue Q x y := binaryBlock_polynomial values
    rw [eq,affineBinaryValue,show Q 0 = 0 from (congrArg (rename (R := k) rows) zero).trans (map_zero _)]
    ring
  have bound : G.degreeOf (σ (binaryFirstIndex m)) ≤ 1 := form ▸ add
    ((degreeOf_mul_X_self _ _).trans (by omega)) (by omega)
  omega

private theorem binaryCritical_degree {k : Type} [Field k] (q : Vec (Poly k m) 6) (degree : ∀ i, (q i).totalDegree ≤ 3) :
    (q 0*affineBinaryDiscriminant q*affineBinaryCritical q).totalDegree ≤ 21 := by
  have degN (n : ℕ) : (n : Poly k m).totalDegree = 0 := by
    rw [← map_natCast (C : k →+* Poly k m)]; exact totalDegree_C _
  have prod (i j) : (q i*q j).totalDegree ≤ 6 := (totalDegree_mul ..).trans (by linarith [degree i,degree j])
  have scale (n : ℕ) (i j) : ((n:Poly k m)*q i*q j).totalDegree ≤ 6 := by
    rw [mul_assoc]
    exact (totalDegree_mul ..).trans (by simpa [degN] using prod i j)
  have disc : (affineBinaryDiscriminant q).totalDegree ≤ 6 :=
    (totalDegree_sub ..).trans (max_le (by simpa [sq] using prod 1 1) (scale 4 0 2))
  have shift : (2*q 0*q 4-q 1*q 3).totalDegree ≤ 6 :=
    (totalDegree_sub ..).trans (max_le (scale 2 0 4) (prod 1 3))
  have const : (4*q 0*q 5-q 3^2).totalDegree ≤ 6 :=
    (totalDegree_sub ..).trans (max_le (scale 4 0 5) (by simpa [sq] using prod 3 3))
  have crit : (affineBinaryCritical q).totalDegree ≤ 12 := (totalDegree_add ..).trans
    (max_le ((totalDegree_pow _ 2).trans (by omega)) ((totalDegree_mul ..).trans (by omega)))
  exact (totalDegree_mul ..).trans (by have h := totalDegree_mul (q 0) (affineBinaryDiscriminant q); have := degree 0; omega)

/-- A parameter equation cannot contain the cubic if the latter really
uses the first binary variable. Its pullback is therefore a proper
exceptional intersection regardless of the coefficient heights. -/
theorem regularBinaryChart_of_model {K : Type} [Field K] [NumberField K] (G : Poly K (m+2))
    (σ : Equiv.Perm (Fin (m+2))) (rank : effective G = m+2) (q : Vec (Poly K m) 6)
    (degree : ∀ i, (q i).totalDegree ≤ 3)
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (ha : q 0 ≠ 0) (hd : affineBinaryDiscriminant q ≠ 0) (hm : affineBinaryCritical q ≠ 0) :
    regularBinaryChart G σ := by
  let rows (i : Fin m) := σ (i.castAdd 2)
  let Z := q 0*affineBinaryDiscriminant q*affineBinaryCritical q
  let E := rename rows Z
  let ι := algebraMap K (Alg K)
  have ir : Function.Injective rows := σ.injective.comp (Fin.castAdd_injective m 2)
  have neZ := mul_ne_zero (mul_ne_zero ha hd) hm
  have neE : E ≠ 0 := (rename_eq_zero_iff_of_injective _ ir).not.mpr neZ
  have gE : geometric E ≠ 0 := fun h ↦ neE (MvPolynomial.map_injective ι ι.injective (h.trans (map_zero _).symm))
  have miss : (geometric E).degreeOf (σ (binaryFirstIndex m)) = 0 := by
    change (map ι (rename rows Z)).degreeOf _ = 0
    rw [map_rename]
    by_contra h
    obtain ⟨i,_,eq⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
    have v := congrArg Fin.val (σ.injective eq)
    change i.val = m+0 at v
    omega
  have dg : (geometric G).degreeOf (σ (binaryFirstIndex m)) = G.degreeOf (σ (binaryFirstIndex m)) := by
    change (map ι G).degreeOf (σ (binaryFirstIndex m)) = G.degreeOf (σ (binaryFirstIndex m))
    rw [degreeOf_eq_sup,degreeOf_eq_sup,support_map_of_injective G ι.injective]
  have proper : ¬ geometric G ∣ geometric E := by
    rintro ⟨J,eq⟩
    have nz : geometric G*J ≠ 0 := eq ▸ gE
    rw [eq,degreeOf_mul_eq (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dg] at miss
    have pos := effective_degreeOf_pos rank (σ (binaryFirstIndex m))
    omega
  refine ⟨E,fun z i ↦ eval z (q i),(totalDegree_rename_le rows Z).trans (binaryCritical_degree q degree),proper,?_⟩
  intro x hx regular
  rw [show E = rename rows Z from rfl,eval_rename] at regular
  change eval (binaryBlockBase σ x) Z ≠ 0 at regular
  have openSet : eval (binaryBlockBase σ x) (q 0) *
      affineBinaryDiscriminant (fun i ↦ eval (binaryBlockBase σ x) (q i)) *
      affineBinaryCritical (fun i ↦ eval (binaryBlockBase σ x) (q i)) ≠ 0 := by
    simpa only [Z,map_mul,affineBinaryDiscriminant,affineBinaryCritical,map_add,map_sub,map_pow,map_ofNat] using regular
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul openSet),right_ne_zero_of_mul (left_ne_zero_of_mul openSet),
    right_ne_zero_of_mul openSet,(values x).symm.trans hx⟩

end DimensionGrowth
