/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseGraph
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialCompactModule
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! A choice of compact ranks on bounded regular phases which need not extend
to polynomials on their affine closure. The two functions become coordinate
polynomials on their joint graph. The graph supplies the seed rank before applying
the open and constructible compact models. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier
namespace BettiPhaseGraph

variable {k : Type} [Field k] [Fintype k] {n b : ℕ}

def coordinate (j : Fin 2) : Poly (Alg k) (n+2) := X (j.natAdd n)

omit [Fintype k] in
theorem unit_nonzero (A : Phase k 0 n) (size : A.bounded b) :
    ∀ y ∈ graph (A.domain 0) (A.value 0) (A.unit 0), eval y (coordinate 1) ≠ 0 := by
  intro y hy
  have coord := congrFun hy.2 (1 : Fin 2)
  change back y 1 = A.unit 0 (front y) at coord
  let x := Fin.append (0 : Vec (Alg k) 0) (front (n := 2) y)
  have par : front (n := n) x = 0 := Subsingleton.elim ..
  have source : back (m := 0) x = front (n := 2) y := funext (Fin.append_right 0 (front y))
  have member : x ∈ joint A.domain := by
    change back x ∈ A.domain (front x)
    rw [par,source]
    exact hy.1
  have nz := size.2.2.2.2.2 x member
  change A.unit (front x) (back x) ≠ 0 at nz
  rw [par,source] at nz
  rw [coordinate,eval_X]
  change back y 1 ≠ 0
  rwa [coord]

/-- The compact cohomology module of the two coordinate functions on the
simultaneous graph of the given phase and its invertible unit. -/
def compactModule (A : Phase k 0 n) (size : A.bounded b) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  geometricWeightedPolynomialCompactModule (graph (A.domain 0) (A.value 0) (A.unit 0))
    (coordinate 0) (coordinate 1) ⟨_,complexity_nullary A size⟩ (unit_nonzero A size) odd ι ψ i

def rank (seed : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ} (A : Phase k p n)
    (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) : ℕ := by
  classical
  exact if h : ringChar k ≠ 2 ∧ ∃ c, (A.geometricFibre z).bounded c then
    finrank Coeff (compactModule (A.geometricFibre z) h.2.choose_spec h.1 ι ψ i)
  else seed.rank A ψ z i

end BettiPhaseGraph

/-- Use compact graph cohomology for the seed rank on bounded regular fibres
in odd characteristic. All operations use the same coefficient embedding. -/
def EtaleData.withBettiGraphRanks (seed : EtaleData) (ι : Coeff →+* ℂ) : EtaleData :=
  { seed with rank := BettiPhaseGraph.rank seed ι }

end DimensionGrowth
