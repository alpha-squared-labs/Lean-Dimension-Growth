/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryProjector

/-! Projected finite-field point counts follow the open and closed rows
of a support selector, with the original two polynomial values. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry
open scoped Classical
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E F : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Field F] [Algebra k E] [Algebra F E]
    {n : ℕ} (j : E →ₐ[k] Alg k) (P Q : Poly F n) (ψ : AddChar k ℂ)

/-- `I` contains all equations imposed by closed branches above the current row. -/
def polynomialRowsProjectedCount : Ideal (Poly F n) → List (Ideal (Poly F n) × Bool) → ℂ
  | _, [] => 0
  | I, (J,b)::t => (if b then polynomialProjectedCount j I P Q ψ - polynomialProjectedCount j (I⊔J) P Q ψ else 0) +
      polynomialRowsProjectedCount (I⊔J) t

/-- An accepted point lies in the first open row it meets. -/
def polynomialRowsAccept (x : Vec E n) : List (Ideal (Poly F n) × Bool) → Prop
  | [] => False
  | (I,b)::t => if (∀ f ∈ I, aeval x f = 0) then polynomialRowsAccept x t else b = true

private theorem sumPredicate {M : Type*} [Fintype M] (p : M → Prop) [DecidablePred p] (u : M → ℂ) :
    (∑ x : M, if p x then u x else 0) = ∑ x : Subtype p, u x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) u

variable {P Q}
def projectedValueAt (x : Vec E n) (P Q : Poly F n) (ψ : AddChar k ℂ) :=
  projectedTwistCount ψ fun g ↦
    let D := deckTwistCoordinates j (phaseDeckCoordinates k g)
    (Nat.card ({w : E // w^Fintype.card k-w = aeval x P-D.offset} × {y : E // D.scale*y^2 = aeval x Q}) : ℂ)

private theorem projectedSum {M : Type*} [Fintype M] (v : M → PhaseDeck k → ℂ) :
    projectedTwistCount ψ (fun g ↦ ∑ x, v x g) = ∑ x, projectedTwistCount ψ (v x) := by
  simp only [projectedTwistCount,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]

variable (P Q)
theorem polynomialProjectedCount_sum (I : Ideal (Poly F n)) : polynomialProjectedCount j I P Q ψ =
    ∑ x : Vec E n, if (∀ f ∈ I, aeval x f = 0) ∧ aeval x Q ≠ 0 then projectedValueAt j x P Q ψ else 0 := by
  rw [sumPredicate]
  let S := {x : Vec E n // (∀ f ∈ I, aeval x f = 0) ∧ aeval x Q ≠ 0}
  let roots (x : S) (g : PhaseDeck k) :=
    let D := deckTwistCoordinates j (phaseDeckCoordinates k g)
    {w : E // w^Fintype.card k-w = aeval x.val P-D.offset} × {y : E // D.scale*y^2 = aeval x.val Q}
  let v (x : S) (g : PhaseDeck k) := (Nat.card (roots x g) : ℂ)
  apply Eq.trans _ (projectedSum ψ v)
  apply congrArg (projectedTwistCount ψ)
  funext g
  change (Nat.card (Σ x : S, roots x g) : ℂ) = ∑ x : S, (Nat.card (roots x g) : ℂ)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]

omit [Fintype E] in
private theorem vanishes_sup (I J : Ideal (Poly F n)) (x : Vec E n) :
    (∀ f ∈ I ⊔ J, aeval x f = 0) ↔ (∀ f ∈ I, aeval x f = 0) ∧ ∀ f ∈ J, aeval x f = 0 :=
  (sup_le_iff (a := I) (b := J) (c := RingHom.ker (aeval x : Poly F n →ₐ[F] E).toRingHom))

/-- Exact equality of the numerical recursion and the weighted sum of its
accepted rational points, including empty rows and empty unit loci. -/
theorem polynomialRowsProjectedCount_sum (I : Ideal (Poly F n)) (rows : List (Ideal (Poly F n) × Bool)) :
    polynomialRowsProjectedCount j P Q ψ I rows = ∑ x : Vec E n,
      if (∀ f ∈ I, aeval x f = 0) ∧ aeval x Q ≠ 0 ∧ polynomialRowsAccept x rows then projectedValueAt j x P Q ψ else 0 := by
  induction rows generalizing I with
  | nil => simp [polynomialRowsProjectedCount,polynomialRowsAccept]
  | cons row tail ih =>
    rcases row with ⟨J,b⟩
    cases b
    · simp only [polynomialRowsProjectedCount,Bool.false_eq_true,ite_false,zero_add,ih,polynomialRowsAccept]
      apply Finset.sum_congr rfl
      intro x _
      rw [vanishes_sup]
      by_cases h : ∀ f ∈ J, aeval x f = 0
      · simp [iff_true_intro h]
      · simp [iff_false_intro h]
    · simp only [polynomialRowsProjectedCount,ite_true,polynomialProjectedCount_sum,ih,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,polynomialRowsAccept]
      apply Finset.sum_congr rfl
      intro x _
      rw [vanishes_sup]
      by_cases h : ∀ f ∈ J, aeval x f = 0
      · simp [iff_true_intro h]
      · simp [iff_false_intro h]

variable {m : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t₀" => extendVec j.toRingHom z
local notation "rat" => {x : Vec E n // extendVec j.toRingHom x ∈ A.domain (t₀)}

include desc in
theorem extensionSum_projectedValueAt (odd : ringChar k ≠ 2) {b : ℕ} (bound : A.bounded b)
    (values : ∀ x : rat, j (aeval x.val P) = A.value (t₀) (extendVec j.toRingHom x.val) ∧
      j (aeval x.val Q) = A.unit (t₀) (extendVec j.toRingHom x.val)) :
    extensionSum A j ψ z = ∑ x : Vec E n, if extendVec j.toRingHom x ∈ A.domain (t₀) then projectedValueAt j x P Q ψ else 0 := by
  rw [sumPredicate]
  let roots (x : rat) (g : PhaseDeck k) :=
    let D := deckTwistCoordinates j (phaseDeckCoordinates k g)
    {w : E // w^Fintype.card k-w = aeval x.val P-D.offset} × {y : E // D.scale*y^2 = aeval x.val Q}
  let v (x : rat) (g : PhaseDeck k) := (Nat.card (roots x g) : ℂ)
  apply Eq.trans _ (projectedSum ψ v)
  have total := phaseDeckFixed_trace j A desc z ψ odd bound
  rw [← (phaseDeckCoordinates k).sum_comp] at total
  simp_rw [← arithmeticDeckCharacter_apply] at total
  have row (g : PhaseDeck k) : (∑ x : rat, v x g) = Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) := by
    let D := deckTwistCoordinates j (phaseDeckCoordinates k g)
    let e := translatedLiftsOfPointEquiv j A desc z (Equiv.refl (rat)) (fun x ↦ aeval x.val P) (fun x ↦ aeval x.val Q) values _ D
    rw [← Nat.card_congr e]
    change (∑ x : rat, (Nat.card (roots x g):ℂ)) = (Nat.card (Σ x : rat, roots x g):ℂ)
    simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  unfold projectedTwistCount
  simp_rw [row]
  rw [total,mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by norm_num))]

end DimensionGrowth.Deligne
