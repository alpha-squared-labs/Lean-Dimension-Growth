/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseCoverCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneWeightedPermutation

/-! Sections of the character line on a discrete geometric phase fibre.
The action is induced by moving both roots on the actual covering space. -/
@[expose] public noncomputable section
set_option quotPrecheck false
open scoped Classical
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "S" => ↥(A.domain (t))
local notation "P" => phaseFibrePermutation j A desc z
local notation "φ" => phaseFieldFrobenius j
local notation "AS" x:arg => Fibre k (A.value (t) (x : S).val)
local notation "Sq" x:arg => {b : Alg k // b^2 = A.unit (t) (x : S).val}
local notation "a₀" x:arg => phaseAdditiveRoot j A z x
local notation "b₀" x:arg => phaseSquareRoot j A z x

def squareRootNeg {Ω : Type} [Field Ω] {u : Ω} (b : {v : Ω // v^2 = u}) : {v : Ω // v^2 = u} :=
  ⟨-b.val,by simpa using b.property⟩

/-- Equivariance under translations on the Artin–Schreier roots and under
the involution on the square roots. -/
def phaseCharacterSections (ψ : AddChar k ℂ) :
    Submodule ℂ ((x : S) → AS x → Sq x → ℂ) where
  carrier := {f | (∀ x a b v, f x (shift a v) b = ψ v * f x a b) ∧
    ∀ x a b, f x a (squareRootNeg b) = -f x a b}
  zero_mem' := by
    constructor
    · intro x a b v
      exact (mul_zero _).symm
    · intro x a b
      exact neg_zero.symm
  add_mem' {f g} hf hg := by
    constructor
    · intro x a b v
      exact ((congrArg₂ (·+·) (hf.1 x a b v) (hg.1 x a b v)).trans (mul_add ..).symm)
    · intro x a b
      exact ((congrArg₂ (·+·) (hf.2 x a b) (hg.2 x a b)).trans (neg_add ..).symm)
  smul_mem' c f hf := by
    constructor
    · intro x a b v
      change c * f x (shift a v) b = ψ v * (c * f x a b)
      rw [hf.1,mul_left_comm]
    · intro x a b
      change c * f x a (squareRootNeg b) = -(c * f x a b)
      rw [hf.2,mul_neg]

def phaseSquareFrobenius (x : S) (b : Sq x) : Sq ((P) x) :=
  ⟨(φ) b.val,by rw [← map_pow,b.property,(phaseFibrePermutation_values j A desc z x).2]⟩

/-- Pullback by arithmetic Frobenius on functions on the covers gives
geometric Frobenius on sections. -/
def phaseSectionFrobenius (ψ : AddChar k ℂ) : Module.End ℂ (phaseCharacterSections j A z ψ) where
  toFun f := ⟨fun x a b ↦ f.val ((P) x) (phaseRootFrobenius j A desc z x a) (phaseSquareFrobenius j A desc z x b),by
    constructor
    · intro x a b v
      have eq : phaseRootFrobenius j A desc z x (shift a v) =
          shift (phaseRootFrobenius j A desc z x a) v :=
        Subtype.ext (by change (φ) (a.val + algebraMap k (Alg k) v) = _; rw [map_add,AlgEquiv.commutes]; rfl)
      dsimp only
      rw [eq]
      exact f.property.1 _ _ _ _
    · intro x a b
      have eq : phaseSquareFrobenius j A desc z x (squareRootNeg b) =
          squareRootNeg (phaseSquareFrobenius j A desc z x b) := Subtype.ext (map_neg (φ) b.val)
      dsimp only
      rw [eq]
      exact f.property.2 _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Choosing one lift of each point trivializes its one-dimensional
character space. The inverse extends the function by both character laws. -/
def phaseSectionEvaluation (ψ : AddChar k ℂ) (odd : (2 : Alg k) ≠ 0)
    (unit : ∀ x : S, A.unit (t) x.val ≠ 0) :
    phaseCharacterSections j A z ψ ≃ₗ[ℂ] (S → ℂ) where
  toFun f x := f.val x (a₀ x) (b₀ x)
  invFun f := ⟨fun x a b ↦ ψ (coordinate (a₀ x) a) * (if b = (b₀ x) then f x else - f x),by
    constructor
    · intro x a b v
      dsimp only
      rw [coordinate_shift,ψ.map_add_eq_mul]
      ring
    · intro x a b
      dsimp only
      have diff : squareRootNeg (b₀ x) ≠ (b₀ x) := by
        intro eq
        have neg : -(b₀ x).val = (b₀ x).val := congrArg Subtype.val eq
        have prod : (2 : Alg k)*(b₀ x).val = 0 := by linear_combination -neg
        exact unit x ((b₀ x).property.symm.trans (by rw [(mul_eq_zero.mp prod).resolve_left odd]; simp))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (b.property.trans (b₀ x).property.symm) with h | h
      · rw [show b = (b₀ x) from Subtype.ext h]
        rw [ite_eq_right diff,ite_eq_left rfl,mul_neg]
      · have e : b = squareRootNeg (b₀ x) := Subtype.ext h
        have sq : squareRootNeg b = (b₀ x) := Subtype.ext (by change - b.val = _; rw [h,neg_neg])
        rw [sq,ite_eq_left rfl,ite_eq_right (e ▸ diff),mul_neg,neg_neg]⟩
  left_inv f := by
    apply Subtype.ext
    funext x a b
    have eq : shift (a₀ x) (coordinate (a₀ x) a) = a := Subtype.ext (coordinate_spec (a₀ x) a).symm
    have eq' := f.property.1 x (a₀ x) b (coordinate (a₀ x) a)
    rw [eq] at eq'
    change ψ _ * (if b = (b₀ x) then _ else _) = _
    rw [eq']
    congr 1
    split <;> rename_i test
    · rw [test]
    · have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp (b.property.trans (b₀ x).property.symm)).resolve_left (fun h ↦ test (Subtype.ext h))
      exact (f.property.2 x (a₀ x) (b₀ x)).symm.trans
        (congrArg (f.val x (a₀ x)) (Subtype.ext hn.symm))
  right_inv f := funext fun x ↦ by
    change ψ (coordinate (a₀ x) (a₀ x)) * (if (b₀ x) = (b₀ x) then f x else - f x) = f x
    rw [coordinate_self,ψ.map_zero_eq_one,one_mul,ite_eq_left rfl]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem phaseSectionFrobenius_evaluate (ψ : AddChar k ℂ) (odd : (2 : Alg k) ≠ 0)
    (unit : ∀ x : S, A.unit (t) x.val ≠ 0) (f : phaseCharacterSections j A z ψ) :
    phaseSectionEvaluation j A z ψ odd unit (phaseSectionFrobenius j A desc z ψ f) =
      weightedPermutation (P) (phaseFrobeniusMultiplier j A desc z ψ) (phaseSectionEvaluation j A z ψ odd unit f) := by
  funext x
  let a := phaseRootFrobenius j A desc z x (a₀ x)
  let b := phaseSquareFrobenius j A desc z x (b₀ x)
  let y := (P) x
  have eq : shift (a₀ y) (phaseAdditiveTranslation j A desc z x) = a :=
    Subtype.ext (coordinate_spec (a₀ y) a).symm
  change f.val y a b = ((phaseSquareSign j A desc z x : ℂ) * ψ _) * f.val y (a₀ y) (b₀ y)
  rw [← eq,f.property.1]
  by_cases h : b = (b₀ y)
  · have yes : (φ) (b₀ x).val = (b₀ y).val := congrArg Subtype.val h
    simp [phaseSquareSign,yes,h,y]
  · have no : (φ) (b₀ x).val ≠ (b₀ y).val := fun test ↦ h (Subtype.ext test)
    have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp (b.property.trans (b₀ y).property.symm)).resolve_left no
    rw [show b = squareRootNeg (b₀ y) from Subtype.ext hn,f.property.2]
    rw [phaseSquareSign,ite_eq_right no]
    simp

end DimensionGrowth.Deligne
