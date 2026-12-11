/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalMinors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The determinant at one smooth residue point in the unequal-width plane curve estimate of the
ruled-slice and cubic threefold counts. All divisibilities concern the evaluations of the original
sections in the original ring. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {R k : Type*} [CommRing R] [Field k]

/-- At precision q, a plane curve with a smooth reduction has at most
q columns of generators for polynomial evaluations in one residue class. -/
theorem smoothPlaneCurve_columns {m : ℕ} (red : R →+* k) (surj : Function.Surjective red)
    {g : Poly R 2} {x : Fin m → Vec R 2} (ctx : jetContext red g x) (o : Fin m)
    (p : Fin m → Poly R 2) (q : ℕ) :
    columnApproximation (RingHom.ker red) (of fun i j ↦ eval (x i) (p j)) q q := by
  classical
  obtain ⟨V,gen⟩ := smoothJetGenerators (n := 1) surj ctx o 0 q
  choose c hc using fun j ↦ gen (p j)
  let T := jetExponents 1 q
  let e : T ≃ Fin q := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,curveJet_count])
  let U := of fun i (a : Fin q) ↦ V (e.symm a).val i
  let W := of fun (a : Fin q) j ↦ c j (e.symm a).val
  refine ⟨U,W,fun i j ↦ ?_⟩
  have expansion : (U*W) i j = ∑ d ∈ T, c j d * V d i := by
    calc
      _ = ∑ a : Fin q, c j (e.symm a).val * V (e.symm a).val i := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      _ = ∑ d : T, c j d.val * V d.val i := e.symm.sum_comp (fun d : T ↦ c j d.val * V d.val i)
      _ = _ := Finset.sum_coe_sort T (fun d ↦ c j d * V d i)
  simpa only [of_apply,expansion,pow_zero,one_mul,Nat.mul_zero,Nat.zero_add,T] using hc j i

/-- On an affine plane curve, m integral points in a single smooth
residue class give order at least m choose 2 for every evaluation determinant. -/
theorem smoothAffinePlaneCurve_det [IsDedekindDomain R] {m : ℕ} (red : R →+* k)
    (surj : Function.Surjective red) (hp : RingHom.ker red ≠ ⊥)
    {g : Poly R 2} {x : Fin m → Vec R 2} (ctx : jetContext red g x) (p : Fin m → Poly R 2) :
    (of fun i j ↦ eval (x i) (p j)).det ∈ (RingHom.ker red)^(m.choose 2) := by
  classical
  let : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  have budget : (∑ j ∈ Finset.range m, (m-(j+1))) = m.choose 2 := by
    calc
      _ = ∑ j ∈ Finset.range m, (m-1-j) := Finset.sum_congr rfl fun j _ ↦ by omega
      _ = ∑ j ∈ Finset.range m, j := Finset.sum_range_reflect id m
      _ = _ := (Finset.sum_range_id m).trans (Nat.choose_two_right m).symm
  have h := originalDet_mem_of_precision (RingHom.ker red) hp (of fun i j ↦ eval (x i) (p j)) id m
    (fun j hj ↦ smoothPlaneCurve_columns red surj ctx ⟨j,hj⟩ p (j+1))
  simpa only [Fintype.card_fin,id_eq,budget] using h

private def coordinateSlice {n : ℕ} (j : Fin (n+1)) (a : R) : Poly R (n+1) →ₐ[R] Poly R n :=
  aeval (j.insertNth (C a) X)

private theorem coordinateSlice_eval {n : ℕ} (j : Fin (n+1)) (a : R)
    (p : Poly R (n+1)) (z : Vec R n) :
    eval z (coordinateSlice j a p) = eval (j.insertNth a z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [coordinateSlice]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p l hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    congr 1
    induction l using j.succAboveCases <;> simp [coordinateSlice]

private theorem coordinateSlice_pderiv {n : ℕ} (j : Fin (n+1)) (a : R) (i : Fin n)
    (p : Poly R (n+1)) :
    pderiv i (coordinateSlice j a p) = coordinateSlice j a (pderiv (j.succAbove i) p) := by
  rw [coordinateSlice,pderiv_aeval,j.sum_univ_succAbove]
  simp [pderiv_X,Pi.single_apply]

private theorem smooth_freeDerivative {n δ : ℕ} {F : Poly k (n+1)} (hom : F.IsHomogeneous δ)
    {b : Vec k (n+1)} (on : eval b F = 0) (j : Fin (n+1)) (bj : b j ≠ 0)
    (smooth : ∃ l, eval b (pderiv l F) ≠ 0) : ∃ i, eval b (pderiv (j.succAbove i) F) ≠ 0 := by
  by_contra! vanish
  have euler : (∑ l, b l * eval b (pderiv l F)) = 0 := by
    simpa only [map_sum,map_mul,eval_X,nsmul_eq_mul,map_natCast,on,mul_zero] using
      congrArg (eval b) hom.sum_X_mul_pderiv
  rw [j.sum_univ_succAbove] at euler
  have atj : eval b (pderiv j F) = 0 := (mul_eq_zero.mp (by simpa [vanish] using euler)).resolve_left bj
  obtain ⟨l,hl⟩ := smooth
  apply hl
  induction l using j.succAboveCases <;> first | exact atj | apply vanish

/-- Representatives of any occupied projective class can be put on the
same integral affine chart by row scalings which are units at the prime.
The first coordinate in this chart is allowed to be any local unit. -/
theorem projectiveClass_commonChart {n m : ℕ} (red : R →+* k) (x : Fin m → Vec R (n+1))
    (b : Vec k (n+1)) (j : Fin (n+1)) (bj : b j ≠ 0)
    (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b) :
    ∃ (a : R) (c : k) (u : Fin m → R) (z : Fin m → Vec R n), red a ≠ 0 ∧ c ≠ 0 ∧
      (∀ i, red (u i) ≠ 0) ∧ (∀ i, j.insertNth a (z i) = u i • x i) ∧
      (∀ i, red ∘ (u i • x i) = c • b) ∧ (∀ i, red ∘ z i = j.removeNth (c • b)) := by
  classical
  choose s ns rep using repr
  let a := ∏ i, x i j
  let u i := ∏ r ∈ Finset.univ.erase i, x r j
  let y i := u i • x i
  have pivot (i) : y i j = a := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have unit (i) : red (x i j) ≠ 0 := by
    change (red ∘ x i) j ≠ 0
    rw [rep i]
    exact mul_ne_zero (ns i) bj
  have ua : red a ≠ 0 := by simpa only [a,map_prod] using Finset.prod_ne_zero_iff.mpr (fun i _ ↦ unit i)
  have uu (i) : red (u i) ≠ 0 := by
    dsimp only [u]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ unit r
  let c := red a / b j
  have nc : c ≠ 0 := div_ne_zero ua bj
  have ry (i) : red ∘ y i = c • b := by
    have eq : red ∘ y i = (red (u i) * s i) • b := by
      funext h
      change red (u i * x i h) = (red (u i) * s i) * b h
      rw [map_mul,show red (x i h) = s i * b h from congrFun (rep i) h,mul_assoc]
    have scalar : red (u i) * s i = c := (eq_div_iff bj).mpr <|
      (congrFun eq j).symm.trans (congrArg red (pivot i))
    rwa [scalar] at eq
  let z i := j.removeNth (y i)
  let b' := j.removeNth (c • b)
  have restore (i) : j.insertNth a (z i) = y i := by
    funext h
    induction h using j.succAboveCases <;> simp [z,pivot,Fin.removeNth]
  have rz (i) : red ∘ z i = b' := funext fun h ↦ congrFun (ry i) (j.succAbove h)
  exact ⟨a,c,u,z,ua,nc,uu,restore,ry,rz⟩

/-- Simultaneous integral normalization of an occupied projective smooth
residue class, in any hypersurface dimension. The factors are units at the
specified prime and the same affine chart works for every homogeneous test. -/
theorem smoothProjectiveClass_jetChart {n δ m : ℕ} (red : R →+* k) (F : Poly R (n+2))
    (hom : F.IsHomogeneous δ) (x : Fin m → Vec R (n+2)) (on : ∀ i, eval (x i) F = 0)
    (b : Vec k (n+2)) (nb : b ≠ 0) (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b)
    (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red F)) ≠ 0) (o : Fin m) :
    ∃ (u : Fin m → R) (g : Poly R (n+1)) (z : Fin m → Vec R (n+1))
      (slice : Poly R (n+2) →ₐ[R] Poly R (n+1)), (∀ i, red (u i) ≠ 0) ∧ jetContext red g z ∧
        ∀ {t : ℕ} (p : Poly R (n+2)), p.IsHomogeneous t → ∀ i, eval (z i) (slice p) = u i^t * eval (x i) p := by
  classical
  obtain ⟨j,bj⟩ : ∃ j, b j ≠ 0 := by by_contra! zero; exact nb (funext zero)
  choose s ns rep using repr
  let H := MvPolynomial.map red F
  have hH : H.IsHomogeneous δ := hom.map red
  have bon : eval b H = 0 := by
    have eq := congrArg red (on o)
    rw [map_eval,rep o,hH.eval_smul,map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (ns o))
  obtain ⟨l,deriv⟩ := smooth_freeDerivative hH bon j bj smooth
  obtain ⟨a,c,u,z,_,nc,uu,restore,ry,rz⟩ := projectiveClass_commonChart red x b j bj
    (fun i ↦ ⟨s i, ns i, rep i⟩)
  let b' := j.removeNth (c • b)
  let g := coordinateSlice j a F
  have ctx : jetContext red g z := by
    refine ⟨fun i ↦ ?_,b',fun i h ↦ congrFun (rz i) h,l,?_⟩
    · rw [show g = _ from rfl,coordinateSlice_eval,restore]
      change eval (u i • x i) F = 0
      rw [hom.eval_smul,on,mul_zero]
    · have eq : red (eval (z o) (pderiv l g)) = eval (c • b) (pderiv (j.succAbove l) H) := by
        rw [show g = coordinateSlice j a F from rfl,coordinateSlice_pderiv,coordinateSlice_eval,restore,
          map_eval,← pderiv_map,ry]
      rw [map_eval,rz,← pderiv_map,(hH.pderiv).eval_smul] at eq
      exact eq ▸ mul_ne_zero (pow_ne_zero _ nc) deriv
  refine ⟨u,g,z,coordinateSlice j a,uu,ctx,?_⟩
  intro t p hp i
  rw [coordinateSlice_eval,restore]
  exact hp.eval_smul ..

/-- Integral representatives of a single smooth projective residue point
give the full binomial exponent on the original rows for forms of the
same degree. The unit coordinate may be any of the three coordinates. -/
theorem smoothProjectivePlaneCurve_det [IsDedekindDomain R] {δ m t : ℕ} (red : R →+* k)
    (surj : Function.Surjective red) (hp : RingHom.ker red ≠ ⊥) (F : Poly R 3)
    (hom : F.IsHomogeneous δ) (x : Fin m → Vec R 3) (on : ∀ i, eval (x i) F = 0)
    (b : Vec k 3) (nb : b ≠ 0) (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b)
    (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red F)) ≠ 0)
    (p : Fin m → Poly R 3) (deg : ∀ l, (p l).IsHomogeneous t) :
    (of fun i l ↦ eval (x i) (p l)).det ∈ (RingHom.ker red)^(m.choose 2) := by
  classical
  by_cases positive : 0 < m
  swap
  · have zero : m = 0 := by omega
    subst m
    simp
  let o : Fin m := ⟨0,positive⟩
  obtain ⟨u,g,z,slice,uu,ctx,scaled⟩ := smoothProjectiveClass_jetChart red F hom x on b nb repr smooth o
  have localBound := smoothAffinePlaneCurve_det red surj hp ctx (fun l ↦ slice (p l))
  have matrixEq : (of fun i l ↦ eval (z i) (slice (p l))) =
      of (fun i l ↦ u i^t * (of fun i l ↦ eval (x i) (p l)) i l) := Matrix.ext fun i l ↦ scaled _ (deg l) i
  rw [matrixEq,det_mul_column] at localBound
  let : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  apply (Ideal.IsPrime.mul_mem_pow _ localBound).resolve_left
  change red (∏ i, u i^t) ≠ 0
  simp only [map_prod,map_pow]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (uu i)

end DimensionGrowth
