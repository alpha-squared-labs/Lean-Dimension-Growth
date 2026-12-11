/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeCellOriginalOrder

/-! One degree bound for all bounded residue primes, fields, characters
and zero patterns on the original parameter space. -/
public noncomputable section
open MvPolynomial AlgebraicGeometry
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All specializations of any format within the chosen arity and format
budgets, including ones carrying additional open and closed tests. -/
theorem smallPrime_uniformOriginalFormat (ι : Coeff →+* ℂ) (b C L : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ), p+n ≤ b → ringChar k ≠ 2 → ringChar k ≤ L →
      ∀ (s : IntegralPatternFormat C) (θ : IntegralPatternRing (p+n+2) C s →+* Alg k)
        (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ P : PrimeSpectrum (Poly (Alg k) p),
          ∃ d : Poly (Alg k) p, d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
            complexity {z | eval z d ≠ 0} (p+(N+1)+1) ∧
              ∀ a ∈ s.2, integralCellOriginalOrderLisseOn s a ι ψ θ P d := by
  classical
  let Primes := {ℓ : Fin (L+1) // ℓ.val.Prime ∧ ℓ.val ≠ 2}
  let I := Primes × Fin (b+1) × Fin (b+1) × ((s : IntegralPatternFormat C) × Finset (Fin s.1.val))
  let prime (q : I) := q.1.val.val
  let degree (q : I) : ℕ := by
    let : Fact (prime q).Prime := ⟨q.1.property.1⟩
    let : Fact (prime q ≠ 2) := ⟨q.1.property.2⟩
    exact (primeFieldSignedCell_uniformCut q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (prime q) ι).choose
  let N := Finset.univ.sup degree
  refine ⟨2^(C*C)*N,?_⟩
  intro k _ _ p n arity odd small s θ ψ nt P
  let ℓ := ringChar k
  let : Fact ℓ.Prime := ⟨CharP.char_is_prime k _⟩
  let : Fact (ℓ ≠ 2) := ⟨odd⟩
  let : Algebra (ZMod ℓ) k := ZMod.algebra _ _
  let : Algebra (ZMod ℓ) (Alg k) := Algebra.compHom (Alg k) (algebraMap (ZMod ℓ) k)
  let Cell := {a // a ∈ s.2}
  let index (a : Cell) : I := (⟨⟨ℓ,by dsimp [ℓ]; omega⟩,Fact.out,odd⟩,
    ⟨p,by omega⟩,⟨n,by omega⟩,⟨s,a.val⟩)
  have localCut (a : Cell) : ∃ d : Poly (Alg k) p, d ∉ P.asIdeal ∧ d.totalDegree ≤ degree (index a) ∧
      integralCellOriginalOrderLisseOn s a.val ι ψ θ P d := by
    obtain ⟨v,transfer⟩ := originalOrderLisseOn_of_primeCell (p:=p) (n:=n) (K:=Alg k) s a.val ι ψ ℓ nt
    obtain ⟨d,live,deg,lisse⟩ := (primeFieldSignedCell_uniformCut p n s a.val ℓ ι).choose_spec
      (Alg k) θ (algebraMap k (Alg k) (v:k)) P
    exact ⟨d,live,deg,transfer θ P d lisse⟩
  choose d live degrees localOn using localCut
  let whole := ∏ a : Cell,d a
  have nonzero : whole ∉ P.asIdeal := by
    intro bad
    obtain ⟨a,_,hit⟩ := P.isPrime.prod_mem_iff.mp bad
    exact live a hit
  have count : Fintype.card Cell ≤ 2^(C*C) := by
    simpa [Cell] using (integralSignedCell_bounds s (p+n+2) ∅ (integralSignedGraphWeightIndex p n)).1
  have deg : whole.totalDegree ≤ 2^(C*C)*N := calc
    _ ≤ ∑ a : Cell,(d a).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _a : Cell,N := Finset.sum_le_sum (fun a _ ↦ (degrees a).trans (Finset.le_sup (f:=degree) (Finset.mem_univ (index a))))
    _ = Fintype.card Cell*N := by simp
    _ ≤ 2^(C*C)*N := Nat.mul_le_mul_right _ count
  refine ⟨whole,nonzero,deg,principalCut_complexity _ deg,?_⟩
  intro a ha V _ _ _ c inside
  apply localOn ⟨a,ha⟩ V c
  intro z
  exact ⟨(inside z).1,fun bad ↦ (inside z).2
    ((c z).isPrime.prod_mem_iff.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,bad⟩)⟩

/-- For bounded residue characteristic, every bounded phase has one
original-parameter cut per component and character for all its signed
cells, all positive precisions of its own character order and all degrees. -/
theorem boundedPhase_smallPrimeOriginalCells (ι : Coeff →+* ℂ) (b L : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n),
      A.bounded b → ringChar k ≠ 2 → ringChar k ≤ L →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b))
        (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ P : PrimeSpectrum (Poly (Alg k) p),
          ∃ d : Poly (Alg k) p, d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
            complexity {z | eval z d ≠ 0} (p+(N+1)+1) ∧
              ∀ a ∈ s.2, integralCellOriginalOrderLisseOn s a ι ψ θ P d := by
  obtain ⟨N,cut⟩ := smallPrime_uniformOriginalFormat ι b (signedGraphFormatBudget b) L
  refine ⟨N,fun k _ _ p n A size odd small ↦ ?_⟩
  obtain ⟨s,θ,parts⟩ := boundedPhase_integralSignedGraphCells A size odd
  exact ⟨s,θ,parts,cut k p n size.1.1 odd small s θ⟩

end DimensionGrowth.Fourier
