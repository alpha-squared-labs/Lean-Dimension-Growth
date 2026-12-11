/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds

/-! Passing to polynomial representatives on the support preserves the bounded
phase hypotheses and the compact rank, even if the given functions have unrelated
values outside that support. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Module
namespace DimensionGrowth
open FourierConstructibleCurve EllipticArtinSchreier
namespace BettiPhaseGraph

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

def represents (P : Poly Ω n) (S : Set (Vec Ω n)) (v : Vec Ω n → Ω) : Prop := ∀ x ∈ S, eval x P = v x

theorem polynomial_of_coordinateClass {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
    {q : Poly (Alg k) n ⧸ vanishingIdeal (Alg k) S}
    (eq : ∀ x : zeroLocus Ω (vanishingIdeal Ω S), x.val ∈ S → evaluation S x q = v x.val) :
    ∃ P, represents P S v :=
  (Ideal.Quotient.mk_surjective q).elim fun P h ↦
    ⟨P,fun x hx ↦ (congrArg (evaluation S ⟨x,zeroLocus_vanishingIdeal_le S hx⟩) h).trans
      (eq ⟨x,zeroLocus_vanishingIdeal_le S hx⟩ hx)⟩


/-- In the nullary product coordinates the two graphs and both regularity
conditions see only values on the specified support. -/
theorem bounded_representatives (A : Phase k 0 n) {b : ℕ} (size : A.bounded b)
    (P Q : Poly Ω n) (hP : represents P (A.domain 0) (A.value 0))
    (hQ : represents Q (A.domain 0) (A.unit 0)) :
    (geometricPolynomialPhaseWithUnit (A.domain 0) P (fun x ↦ eval x Q)).bounded b := by
  let W := joint A.domain
  let V (f : Vec Ω 0 → Vec Ω n → Ω) (y : Vec Ω (0+n)) := f (front y) (back y)
  have eqOn (f : Vec Ω 0 → Vec Ω n → Ω) (R : Poly Ω n) (rep : represents R (A.domain 0) (f 0))
      (x : Vec Ω (0+n)) (hx : x ∈ W) : eval (back x) R = V f x := by
    have par : front (n := n) x = 0 := Subsingleton.elim ..
    change back x ∈ A.domain (front x) at hx
    simpa only [V,par] using rep (back x) (par ▸ hx)
  have domains : W = joint (geometricPolynomialPhaseWithUnit (A.domain 0) P (fun x ↦ eval x Q)).domain := by
    ext x
    change (back x ∈ A.domain (front x)) ↔ back x ∈ A.domain 0
    rw [Subsingleton.elim (front (n := n) x) 0]
  have masks (f R) (rep : represents R (A.domain 0) (f 0)) :
      functionGraph W (V f) = functionGraph W (fun x ↦ eval (back x) R) := by
    ext y
    change (front y ∈ W ∧ _ = V f (front y)) ↔ (front y ∈ W ∧ _ = eval (back (front y)) R)
    exact and_congr_right fun mem ↦ by rw [eqOn f R rep _ mem]
  have regular (f R) (rep : represents R (A.domain 0) (f 0)) (h : regOn W (V f)) :
      regOn W (fun x ↦ eval (back x) R) := by
    intro x hx
    obtain ⟨g,t,nz,eq⟩ := h x hx
    refine ⟨g,t,nz,?_⟩
    intro y hy nonzero
    change eval (back y) R * eval y t = _
    rw [eqOn f R rep y hy]
    exact eq y hy nonzero
  change complexity _ b ∧ complexity (functionGraph _ _) b ∧ complexity (functionGraph _ _) b ∧
    regOn _ _ ∧ regOn _ _ ∧ _
  rw [← domains]
  refine ⟨size.1,?_,?_,regular A.value P hP size.2.2.2.1,regular A.unit Q hQ size.2.2.2.2.1,?_⟩
  · exact (masks A.value P hP) ▸ size.2.1
  · exact (masks A.unit Q hQ) ▸ size.2.2.1
  · intro x hx
    change eval (back x) Q ≠ 0
    rw [eqOn A.unit Q hQ x hx]
    exact size.2.2.2.2.2 x hx

variable [Fintype k]

theorem ranks_of_representatives (base : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ}
    (A : Phase k p n) (z : Vec Ω p) (P Q : Poly Ω n)
    (val : represents P (A.domain z) (A.value z)) (unit : represents Q (A.domain z) (A.unit z))
    (cx : ∃ c, complexity (A.domain z) c) (nz : ∀ x ∈ A.domain z, eval x Q ≠ 0)
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (i : ℕ) :
    (base.withGeometricRanks ι).rank A ψ z i =
      finrank Coeff (geometricWeightedPolynomialCompactModule (A.domain z) P Q cx nz odd ι ψ i) := by
  classical
  let S := A.domain z
  by_cases one : ∀ x ∈ S, eval x Q = 1
  · rw [geometricWeightedPolynomialCompactModule,dite_eq_left one]
    have untwisted (x) (hx : x ∈ S) := (unit x hx).symm.trans (one x hx)
    unfold geometricPolynomialCompactModule
    by_cases pt : S.Nonempty
    · rw [dite_eq_left pt]
      by_cases low : affineDim S ≤ 1
      · rw [dite_eq_left low]
        let M : OpenPhaseModel S (A.value z) :=
          { polynomialOpenModel S P cx pt low with evaluation_eq := fun x hx ↦ val x.val hx }
        exact (geometricRanks_low base ι A ψ z i low).trans (geometricOpenRanks_eq base ι A ψ z i untwisted M)
      · rw [dite_eq_right low]
        let M : ConstructiblePhaseModel (k := k) S (A.value z) :=
          { polynomialConstructibleModel S P cx pt with evaluation_eq := fun x hx ↦ val x.val hx }
        exact geometricRanks_constructible base ι A ψ z i odd (lt_of_not_ge low) untwisted M
    · rw [dite_eq_right pt]
      have eq := Set.not_nonempty_iff_eq_empty.mp pt
      have low : affineDim S ≤ 1 := by
        rw [eq,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
      have := ModuleCat.isZero_iff_subsingleton.mp (Limits.isZero_zero (ModuleCat.{0} Coeff))
      exact (geometricRanks_low base ι A ψ z i low).trans
        ((geometricOpenRanks_empty base ι A ψ z i eq).trans finrank_zero_of_subsingleton.symm)
  · rw [geometricWeightedPolynomialCompactModule,dite_eq_right one]
    have pt := inhabited_of_nontrivialUnit S Q one
    let M : ConstructiblePhaseModel (k := k) S (A.value z) :=
      { polynomialConstructibleModel S P cx pt with evaluation_eq := fun x hx ↦ val x.val hx }
    let U : ConstructiblePhaseModel (k := k) S (A.unit z) :=
      { polynomialConstructibleModel S Q cx pt with evaluation_eq := fun x hx ↦ unit x.val hx }
    have nonzero x (hx : x ∈ S) : A.unit z x ≠ 0 := (unit x hx) ▸ nz x hx
    have varies : ¬ ∀ x ∈ S, A.unit z x = 1 := fun h ↦ one (fun x hx ↦ (unit x hx).trans (h x hx))
    exact geometricRanks_kummer base ι A ψ z i M U nonzero odd varies

end BettiPhaseGraph
end DimensionGrowth
