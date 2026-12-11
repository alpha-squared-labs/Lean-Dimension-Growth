/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFinitePhaseTrace

/-! Fixed lifts of the original arithmetic Frobenius up to a prescribed
translation on the Artin–Schreier cover and sign on the quadratic cover.
Only the rational points of the base need to be finite. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
set_option quotPrecheck false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "S" => ↥(A.domain (t))
local notation "rat" => {y : Vec E n // extendVec j.toRingHom y ∈ A.domain (t)}
local notation "base" y:arg => ((phaseFibreFixedEquiv j A desc z).symm (y : rat)).val
local notation "P" => phaseFibrePermutation j A desc z
local notation "φ" => phaseFieldFrobenius j
local notation "AS" x:arg => Fibre k (A.value (t) (x : S).val)
local notation "Sq" x:arg => {b : Alg k // b^2 = A.unit (t) (x : S).val}
local notation "a₀" x:arg => phaseAdditiveRoot j A z x
local notation "b₀" x:arg => phaseSquareRoot j A z x

/-- The Boolean coordinate is true for the nonidentity quadratic deck action. -/
def phaseDeckIndex (y : rat) : k × Bool :=
  (phaseAdditiveTranslation j A desc z (base y), decide ((φ) (b₀ (base y)).val ≠ (b₀ (base y)).val))

private theorem additiveMove (x : S) (hx : (P) x = x) (u : AS x) :
    (φ) u.val = u.val + algebraMap k (Alg k) (phaseAdditiveTranslation j A desc z x) := by
  have h := coordinate_spec (a₀ ((P) x)) (phaseRootFrobenius j A desc z x (a₀ x))
  change (φ) (a₀ x).val = (a₀ ((P) x)).val + algebraMap k (Alg k) (phaseAdditiveTranslation j A desc z x) at h
  rw [hx] at h
  have eq := coordinate_spec (a₀ x) u
  rw [eq,map_add,(φ).commutes,h]
  abel

private theorem squareNeg_ne {Ω : Type} [Field Ω] {s : Ω} (nz : s ≠ 0) (two : (2 : Ω) ≠ 0) : -s ≠ s := by
  intro h
  have zero : (2 : Ω)*s = 0 := by linear_combination -h
  exact nz ((mul_eq_zero.mp zero).resolve_left two)

private def squareRootCoordinates {Ω : Type} [Field Ω] {u : Ω} (root : {s : Ω // s^2 = u})
    (nz : u ≠ 0) (two : (2 : Ω) ≠ 0) : Bool ≃ {s : Ω // s^2 = u} := by
  let f (b : Bool) := if b then squareRootNeg root else root
  have ne : -root.val ≠ root.val := squareNeg_ne (fun eq ↦ nz (by simpa [eq] using root.property.symm)) two
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    cases a <;> cases b
    · rfl
    · exact (ne (congrArg Subtype.val h).symm).elim
    · exact (ne (congrArg Subtype.val h)).elim
    · rfl
  · intro x
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (x.property.trans root.property.symm) with h | h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩

private theorem squareMove (y : rat) (u : Sq (base y)) :
    (φ) u.val = if (phaseDeckIndex j A desc z y).2 then -u.val else u.val := by
  let x := base y
  have hx : (P) x = x := ((phaseFibreFixedEquiv j A desc z).symm y).property
  let b := b₀ x
  have h : (φ) b.val = b.val ∨ (φ) b.val = -b.val := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,b.property,← (phaseFibrePermutation_values j A desc z x).2,hx]
  have other := sq_eq_sq_iff_eq_or_eq_neg.mp (u.property.trans b.property.symm)
  change (φ) u.val = if decide ((φ) b.val ≠ b.val) then -u.val else u.val
  by_cases eq : (φ) b.val = b.val
  · rcases other with h' | h' <;> simp [h',eq]
  · have neg := h.resolve_left eq
    rcases other with h' | h' <;> simp [h',neg]
    exact Eq.symm

/-- Actual pairs of roots over rational base points satisfying the two
equations for the specified translated Frobenius. -/
def phaseTranslatedLifts (g : k × Bool) :=
  Σ y : rat, {u : AS (base y) × Sq (base y) //
    (φ) u.1.val = u.1.val + algebraMap k (Alg k) g.1 ∧
    (φ) u.2.val = if g.2 then -u.2.val else u.2.val}

private theorem phaseTranslatedCondition (odd : (2 : Alg k) ≠ 0) {b : ℕ} (size : A.bounded b)
    (g : k × Bool) (y : rat) (u : AS (base y) × Sq (base y)) :
    ((φ) u.1.val = u.1.val + algebraMap k (Alg k) g.1 ∧
      (φ) u.2.val = if g.2 then -u.2.val else u.2.val) ↔ phaseDeckIndex j A desc z y = g := by
  rw [additiveMove j A desc z _ ((phaseFibreFixedEquiv j A desc z).symm y).property, squareMove j A desc z y]
  have nz := phaseFibre_unit_ne_zero j A z size (base y)
  have ne := squareNeg_ne (s := u.2.val) (fun h ↦ nz (by rw [← u.2.property,h]; simp)) odd
  let tag := phaseDeckIndex j A desc z y
  change (_ = _ ∧ (if tag.2 then _ else _) = _) ↔ tag = g
  rw [add_left_cancel_iff, (algebraMap k (Alg k)).injective.eq_iff, Prod.ext_iff]
  change (tag.1 = g.1 ∧ _) ↔ tag.1 = g.1 ∧ tag.2 = g.2
  cases tag.2 <;> cases g.2 <;> simp [ne, Ne.symm ne]

/-- Each rational point in the matching deck class has exactly 2·#k lifts. -/
@[no_expose] def phaseTranslatedLiftsEquiv (odd : (2 : Alg k) ≠ 0) {b : ℕ} (size : A.bounded b) (g : k × Bool) :
    phaseTranslatedLifts j A desc z g ≃
      {y : rat // phaseDeckIndex j A desc z y = g} × (k × Bool) := by
  let e (y : rat) := (translateEquiv (a₀ (base y))).prodCongr
    (squareRootCoordinates (b₀ (base y)) (phaseFibre_unit_ne_zero j A z size (base y)) odd)
  exact {
    toFun := fun x ↦ (⟨x.1,(phaseTranslatedCondition j A desc z odd size g x.1 x.2.val).mp x.2.property⟩,
      (e x.1).symm x.2.val)
    invFun := fun x ↦ ⟨x.1.val,⟨(e x.1.val) x.2,(phaseTranslatedCondition j A desc z odd size g x.1.val _).mpr x.1.property⟩⟩
    left_inv := by
      rintro ⟨y,⟨u,hu⟩⟩
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext ((e y).apply_symm_apply u)))
    right_inv := by
      rintro ⟨⟨y,hy⟩,u⟩
      exact Prod.ext rfl ((e y).symm_apply_apply u) }

end DimensionGrowth.Deligne
