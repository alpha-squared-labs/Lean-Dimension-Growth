/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLineEulerDegree
public import DimensionGrowth.FiniteField
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil

/-! The arithmetic input on an affine flag section has the original
extension-field sums. The curve input follows from the line L-polynomials. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k] [Fintype k] {d : ℕ}

def affineFieldPhaseSum (ψ : AddChar k ℂ) (f : Poly k d) (u : Option (Fin d)) (E : Type)
    [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] : ℂ :=
  ∑ x : Fin d → E, ψ (Algebra.trace k E (MvPolynomial.eval₂ (algebraMap k E) x f)) *
    (match u with | none => 1 | some j => (quadraticChar E (x j) : ℂ))

/-- Positive terms use the field extension of precisely that degree. -/
def affineExtensionTrace (ψ : AddChar k ℂ) (f : Poly k d) (u : Option (Fin d)) : ℕ → ℂ
  | 0 => 0
  | n+1 =>
    letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    let E := FiniteField.Extension k (ringChar k) (n+1)
    letI := Fintype.ofFinite E
    affineFieldPhaseSum ψ f u E

/-- The bases in the published ambient bounds for a degree-D additive
phase and, on a principal open, one additional linear factor. -/
def sectionDegreeBase (D : ℕ) (signed : Bool) := if signed then D+3 else D+1

/-- Numerical assertion about the reduced degree of the arithmetic
L-function, independently of any cohomological realization. -/
def PhaseEulerDegreeBound (S : ℕ → ℂ) (B : ℕ) : Prop :=
  ∃ P Q : ℂ[X], HasRationalPhaseL S P Q ∧ ((P.natDegree:ℤ)-Q.natDegree).natAbs ≤ B

theorem PhaseEulerDegreeBound.congr_pos {S T : ℕ → ℂ} {B C : ℕ} (h : PhaseEulerDegreeBound S B)
    (eq : ∀ n, S (n+1) = T (n+1)) (le : B ≤ C) : PhaseEulerDegreeBound T C := by
  obtain ⟨P,Q,⟨p0,q0,log⟩,deg⟩ := h
  have ts : phaseTraceSeries S = phaseTraceSeries T := by ext n; simp [phaseTraceSeries,eq]
  exact ⟨P,Q,⟨p0,q0,ts ▸ log⟩,deg.trans le⟩

omit [Fintype k] in
private theorem lineSum (ψ : AddChar k ℂ) (f : Poly k 1) (u : Option (Fin 1)) (E : Type)
    [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] :
    affineFieldPhaseSum ψ f u E =
      ∑ x : E, ψ (Algebra.trace k E (aeval x ((MvPolynomial.uniqueAlgEquiv k (Fin 1)) f))) *
        (if u.isSome then (quadraticChar E x : ℂ) else 1) := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) E)
  intro x
  have ev := MvPolynomial.eval₂_uniqueAlgEquiv (R := k) (φ := algebraMap k E) (f := f) (a := x)
  cases u with
  | none => exact congrArg (fun y ↦ ψ (Algebra.trace k E y)*1) ev.symm
  | some j =>
    rw [Subsingleton.elim j (default : Fin 1)]
    exact congrArg (fun y ↦ ψ (Algebra.trace k E y)*(quadraticChar E (x default) : ℂ)) ev.symm

/-- In dimension one the required arithmetic Euler bound is unconditional
for every finite field above the degree threshold. -/
theorem affineLine_eulerDegree (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (f : Poly k 1) (u : Option (Fin 1)) (D : ℕ) (degree : f.totalDegree ≤ D) (large : D < ringChar k) :
    PhaseEulerDegreeBound (affineExtensionTrace ψ f u) (sectionDegreeBase D u.isSome) := by
  let g := (MvPolynomial.uniqueAlgEquiv k (Fin 1)) f
  have deg : g.natDegree = f.totalDegree := by
    simpa only [g,AlgEquiv.symm_apply_apply] using (scalarPolynomial_degree g).symm
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  cases u with
  | none =>
    apply PhaseEulerDegreeBound.congr_pos (additiveLine_eulerDegree ψ nt g (deg.trans_lt (degree.trans_lt large)))
    · intro n
      let E := FiniteField.Extension k (ringChar k) (n+1)
      let := Fintype.ofFinite E
      change _ = affineFieldPhaseSum ψ f none E
      rw [lineSum]
      simpa [g, show Module.finrank k E = n+1 from FiniteField.finrank_extension k (ringChar k) _] using polynomialPhase_closedPointTrace E ψ g
    · change g.natDegree + 1 ≤ D+1
      omega
  | some j =>
    let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
    have chi : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr (quadraticChar_ne_one odd)
    apply PhaseEulerDegreeBound.congr_pos (mixedLine_eulerDegree ψ χ chi g)
    · intro n
      let E := FiniteField.Extension k (ringChar k) (n+1)
      let := Fintype.ofFinite E
      change _ = affineFieldPhaseSum ψ f (some j) E
      rw [lineSum]
      simpa only [χ,g, show Module.finrank k E = n+1 from FiniteField.finrank_extension k (ringChar k) _,
        Option.isSome_some,Bool.true_eq,ite_true] using mixedLine_quadraticTrace E odd ψ g
    · change g.natDegree ≤ D+3
      omega

/-- The remaining arithmetic estimate, Adolphson–Sperber (5.27) with
no equations, for sections of dimension at least two. -/
def HigherAffineEulerDegrees (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 →
    ∀ (D : ℕ), D < ringChar k → ∀ (f : Poly k d) (u : Option (Fin d)), f.totalDegree ≤ D →
      PhaseEulerDegreeBound (affineExtensionTrace ψ f u) ((sectionDegreeBase D u.isSome)^d)

theorem affineSection_eulerDegree (higher : 2 ≤ d → HigherAffineEulerDegrees d) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (pos : 0 < d) (D : ℕ) (large : D < ringChar k)
    (f : Poly k d) (u : Option (Fin d)) (degree : f.totalDegree ≤ D) :
    PhaseEulerDegreeBound (affineExtensionTrace ψ f u) ((sectionDegreeBase D u.isSome)^d) := by
  by_cases line : d = 1
  · subst d
    simpa only [pow_one] using affineLine_eulerDegree ψ nt odd f u D degree large
  exact higher (by omega) k ψ nt odd D large f u degree

end DimensionGrowth.BettiPhaseGraph
