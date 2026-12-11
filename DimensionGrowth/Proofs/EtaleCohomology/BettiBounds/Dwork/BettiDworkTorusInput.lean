/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkDegreeEstimate
public import Mathlib.NumberTheory.Padics.Complex
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSmallTorusDegrees
import Mathlib.Algebra.Polynomial.BigOperators

/-! Both the complex factorization and the p-adic slopes refer to the
same algebraic reciprocal roots and poles of the original torus L-function. -/
@[expose] public noncomputable section
open Polynomial Finset Filter
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def torusRootPolynomial {r : ℕ} (v : AlgebraicClosure ℚ →+* ℂ)
    (a : Fin r → (AlgebraicClosure ℚ)ˣ) : ℂ[X] :=
  ∏ i, (1 - C (v (a i)) * Polynomial.X)

theorem torusRootPolynomial_degree {r : ℕ} (v : AlgebraicClosure ℚ →+* ℂ)
    (a : Fin r → (AlgebraicClosure ℚ)ˣ) : (torusRootPolynomial v a).natDegree=r := by
  have one (i : Fin r) := pointFactor_degree (v (a i)) ((map_ne_zero v).mpr (a i).ne_zero)
  change (∏ i,pointFactor (v (a i))).natDegree=_
  rw [natDegree_prod univ (fun i ↦ pointFactor (v (a i))) (fun i _ h ↦ by simpa [h] using one i)]
  simp [one]

/-- Normalization with ord_q(q) = 1 on nonzero algebraic numbers. -/
def torusRootSlope {p : ℕ} [Fact p.Prime] (q : ℕ) (u : AlgebraicClosure ℚ →+* PadicComplex p)
    (z : (AlgebraicClosure ℚ)ˣ) : ℝ := -Real.log ‖u z‖/Real.log q

/-- The q-powers in the Fredholm product translate normalized slopes
by their ordinary integer exponent, for q a positive power of p. -/
theorem torusRootSlope_qpow {p : ℕ} [Fact p.Prime] (q a : ℕ) (qpow : q=p^a) (large : 1<q)
    (u : AlgebraicClosure ℚ →+* PadicComplex p) (z : (AlgebraicClosure ℚ)ˣ) (m : ℕ) :
    -Real.log ‖(q:PadicComplex p)^m*u z‖ / Real.log q=(m:ℝ)+torusRootSlope q u z := by
  have pp : ‖(p:PadicComplex p)‖=(p:ℝ)⁻¹ := by
    simpa using (PadicComplex.norm_extends' p (p:ℚ_[p])).trans (Padic.norm_p (p:=p))
  have qq : ‖(q:PadicComplex p)‖=(q:ℝ)⁻¹ := by simp [qpow,pp,inv_pow]
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have qlog : Real.log (q:ℝ)≠0 := (Real.log_pos (by exact_mod_cast large)).ne'
  have zpos := norm_pos_iff.mpr ((map_ne_zero u).mpr z.ne_zero)
  rw [norm_mul,norm_pow,qq,Real.log_mul (by positivity) zpos.ne',Real.log_pow,Real.log_inv,torusRootSlope]
  field_simp
  ring

/-- Pure case of the arithmetic input of (2.11) and (5.2). The roots
occur with multiplicity in the two realizations. -/
def ToricFredholmComparison (S : ℕ → ℂ) (p q d D : ℕ) [Fact p.Prime] : Prop :=
  ∃ (v : AlgebraicClosure ℚ →+* ℂ) (u : AlgebraicClosure ℚ →+* PadicComplex p)
    (r t : ℕ) (a : Fin r → (AlgebraicClosure ℚ)ˣ) (b : Fin t → (AlgebraicClosure ℚ)ˣ),
    HasRationalPhaseL (if Even d then -S else S) (torusRootPolynomial v a) (torusRootPolynomial v b) ∧
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop,
      let diff := dworkSlopeDifference d (torusRootSlope q u ∘ a) (torusRootSlope q u ∘ b) n
      0≤diff ∧ diff≤dworkSimplexMass d (D*(n:ℝ)-c)/D

theorem toricEulerDegree_of_fredholm {S : ℕ → ℂ} {p q d D : ℕ} [Fact p.Prime] (pos : 0<D)
    (h : ToricFredholmComparison S p q d D) : PhaseEulerDegreeBound S (D^d) := by
  obtain ⟨v,u,r,t,a,b,rat,c,slope⟩ := h
  apply dworkEulerDegree_of_slopeComparison pos
  refine ⟨torusRootPolynomial v a,torusRootPolynomial v b,?_,?_⟩
  · by_cases parity : Even d
    · exact Or.inr (by simpa only [ite_eq_left parity] using rat)
    · exact Or.inl (by simpa only [ite_eq_right parity] using rat)
  · rw [torusRootPolynomial_degree,torusRootPolynomial_degree]
    exact ⟨_,_,c,slope⟩

/-- All p-adic input concerns positive degree, pure phases of dimension
at least two that have no coordinatewise separated presentation. -/
def NonseparatedToricFredholm (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
    ∀ D, 0<D → D<ringChar k → ∀ (J : Type) [Fintype J], Fintype.card J=d →
      ∀ f : MvPolynomial J k, f.totalDegree≤D →
      (¬∃ g : J → Poly k 1, (∀ i,(g i).totalDegree≤D) ∧ f=separatedPhase g) →
      letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
      ToricFredholmComparison (torusExtensionTrace ψ f none) (ringChar k) (Fintype.card k) d D

theorem pureToricDegrees_of_fredholm {d : ℕ} (high : 2≤d) (h : NonseparatedToricFredholm d) :
    NonseparatedPureTorusDegrees d := by
  intro k _ _ ψ nt odd D large J _ card f deg mixed
  by_cases pos : 0<D
  · let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    exact toricEulerDegree_of_fredholm pos (h k ψ nt odd D pos large J card f deg mixed)
  obtain rfl : D=0 := by omega
  have nonempty : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := nonempty
  let g (i : J) : Poly k 1 := if i=j then MvPolynomial.C (f.coeff 0) else 0
  apply (mixed ⟨g,?_,?_⟩).elim
  · intro i; by_cases hit : i=j <;> simp [g,hit]
  · rw [(MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg))]
    simp [separatedPhase,g,apply_ite]

end DimensionGrowth.BettiPhaseGraph
