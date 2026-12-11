/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.FilteredEvaluation

/-! The other primes in the strong coefficient-height cutoff. At each precision, keep one unrestricted row
for each discarded point and a Taylor basis for each smooth residue class.
This bounds every maximal minor of the original evaluation matrix. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {R k : Type*} [CommRing R] [Field k] {n m : ℕ}

/-- One smooth reduction gives a common Taylor basis on exactly the rows
with that residue. The class is allowed to be empty. -/
private theorem residueClass_jets (red : R →+* k) (surj : Function.Surjective red)
    (g : Poly R (n+1)) (x : Fin m → Vec R (n+1)) (on : ∀ i, eval (x i) g = 0)
    (y : Vec k (n+1)) (smooth : ∃ j, eval y (pderiv j (MvPolynomial.map red g)) ≠ 0) (q : ℕ) :
    ∃ V : (Fin n →₀ ℕ) → Fin m → R, ∀ f : Poly R (n+1), ∃ c : (Fin n →₀ ℕ) → R,
      ∀ i, red ∘ x i = y → eval (x i) f - ∑ d ∈ jetExponents n q, c d * V d i ∈ (RingHom.ker red)^q := by
  classical
  by_cases inhabitedClass : ∃ o, red ∘ x o = y
  · obtain ⟨o,ho⟩ := inhabitedClass
    let z (i : Fin m) := if red ∘ x i = y then x i else x o
    have ctx : jetContext red g z := by
      refine ⟨fun i ↦ ?_,y,fun i j ↦ ?_,smooth⟩
      · dsimp only [z]; split <;> apply on
      · dsimp only [z]
        split
        next h => exact congrFun h j
        next => exact congrFun ho j
    obtain ⟨V,jets⟩ := smoothJetGenerators surj ctx o 0 q
    refine ⟨V,fun f ↦ ?_⟩
    obtain ⟨c,hc⟩ := jets f
    exact ⟨c,fun i hi ↦ by simpa [z,hi] using hc i⟩
  · exact ⟨0,fun _ ↦ ⟨0,fun i hi ↦ (inhabitedClass ⟨i,hi⟩).elim⟩⟩

/-- At precision q the rows in u need one generator each. All other rows
use at most one copy of the n-variable Taylor monomials per residue in S. -/
theorem smoothResidues_columnApproximation (red : R →+* k) (surj : Function.Surjective red)
    (g : Poly R (n+1)) (x : Fin m → Vec R (n+1)) (on : ∀ i, eval (x i) g = 0)
    (S : Finset (Vec k (n+1))) (u : Finset (Fin m))
    (cover : ∀ i, i ∉ u → red ∘ x i ∈ S)
    (smooth : ∀ y ∈ S, ∃ j, eval y (pderiv j (MvPolynomial.map red g)) ≠ 0)
    (t q : ℕ) (d : Fin m → Fin (n+1) → ℕ) (deg : ∀ j, ∑ l, d j l ≤ t) :
    columnApproximation (RingHom.ker red) (of (fun i j ↦ ∏ l, x i l ^ d j l)) q
      (u.card + S.card*(jetExponents n q).card) := by
  classical
  let T := jetExponents n q
  choose V jets using fun y : S ↦ residueClass_jets red surj g x on y.val (smooth y.val y.property) q
  let E : u ⊕ (S × T) → Fin m → R := Sum.elim (fun h i ↦ if h.val = i then 1 else 0)
    (fun z i ↦ if i ∉ u ∧ z.1.val = red ∘ x i then V z.1 z.2.val i else 0)
  have size : Fintype.card (u ⊕ (S × T)) = u.card + S.card*T.card := by simp
  rw [← size]
  apply columnApproximation_of_evalSpan x _ q t E _ d deg
  intro f _
  choose c approx using fun y : S ↦ jets y f
  let b : u ⊕ (S × T) → R := Sum.elim (fun i ↦ eval (x i.val) f) (fun z ↦ c z.1 z.2.val)
  refine ⟨∑ h, b h • E h,Submodule.sum_mem _ (fun h _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self h))),?_⟩
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type,Fintype.sum_prod_type,
    E,b,Sum.elim_inl,Sum.elim_inr]
  by_cases ignored : i ∈ u
  · have h (j : u) : j.val = i ↔ j = ⟨i,ignored⟩ :=
      ⟨fun eq ↦ Subtype.ext eq,fun eq ↦ congrArg Subtype.val eq⟩
    simp [ignored,h,mul_ite]
  · have h (j : u) : j.val ≠ i := fun eq ↦ ignored (eq ▸ j.property)
    let y : S := ⟨red ∘ x i,cover i ignored⟩
    have hy (z : S) : z.val = red ∘ x i ↔ z = y :=
      ⟨fun eq ↦ Subtype.ext eq,fun eq ↦ congrArg Subtype.val eq⟩
    simp only [h,ite_false,mul_zero,Finset.sum_const_zero,zero_add,ignored,not_false_eq_true,true_and,hy,mul_ite]
    rw [Finset.sum_eq_single y]
    · simpa only [ite_true,Finset.sum_coe_sort T (fun d ↦ c y d * V y d i)] using approx y i rfl
    · intro z _ ne
      simp [ne]
    · simp

/-- The combined class and discarded-row bound is a bound for the
original ideal. No minor is reselected when the precision changes. -/
theorem smoothResidues_minorIdeal [IsDedekindDomain R] (red : R →+* k) (surj : Function.Surjective red)
    (prime : RingHom.ker red ≠ ⊥) (g : Poly R (n+1)) (x : Fin m → Vec R (n+1))
    (on : ∀ i, eval (x i) g = 0) (S : Finset (Vec k (n+1))) (u : Finset (Fin m))
    (cover : ∀ i, i ∉ u → red ∘ x i ∈ S)
    (smooth : ∀ y ∈ S, ∃ j, eval y (pderiv j (MvPolynomial.map red g)) ≠ 0) (t J : ℕ) :
    monomialIdeal x t ≤ (RingHom.ker red) ^
      (∑ h ∈ Finset.range J, (m - (u.card + S.card*(jetExponents n (h+1)).card))) := by
  have : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  exact monomialIdeal_of_precision _ prime x t J (fun q ↦ u.card + S.card*(jetExponents n q).card)
    (fun d deg j _ ↦ smoothResidues_columnApproximation red surj g x on S u cover smooth t (j+1) d deg)

end DimensionGrowth
