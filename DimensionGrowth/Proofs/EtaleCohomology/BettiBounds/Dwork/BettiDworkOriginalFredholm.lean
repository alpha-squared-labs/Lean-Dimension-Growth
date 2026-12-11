/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOriginalFrobeniusTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRationalFactors
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateTorusTrace
import Mathlib.Tactic

/-! The determinant identity (2.11) for the original finite-field
character, with common algebraic lifts of its extension sums. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k J : Type} [Field k] [Fintype k] [Fintype J]

def dworkBaseMultiplier (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (j : k →+* dworkResidue p) (b : k) (γ : PadicComplex p) (f : MvPolynomial J k) :=
  dworkOrbitProduct p γ (fun w ↦ dworkLiftValue p j (b*f.coeff w)) f.support (Module.finrank (ZMod p) k)

theorem dworkBaseMultiplier_decay (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (j : k →+* dworkResidue p) (b : k) (γ : PadicComplex p) (norm : ‖γ‖^(p-1)=(p:ℝ)⁻¹) (f : MvPolynomial J k) :
    ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧ DworkCoefficientBound ρ (dworkBaseMultiplier p j b γ f) := by
  have small : ‖γ‖<1 := by
    by_contra! big
    have h := one_le_pow₀ big (n:=p-1)
    rw [norm] at h
    exact (not_le_of_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))) h
  obtain ⟨ρ,pos,lt,h⟩ := dworkOrbitProduct_decay p γ small (fun w ↦ dworkLiftValue p j (b*f.coeff w))
    (fun _ ↦ dworkLiftValue_norm p j _) f.support (Module.finrank (ZMod p) k)
  exact ⟨ρ,pos,lt,DworkCoefficientBound.prod pos.le _ _ (fun w hw ↦
    DworkCoefficientBound.prod pos.le _ _ (fun i _ ↦ h w hw i))⟩

theorem dworkTorus_fredholm [Fact (ringChar k).Prime] (ψ : AddChar k ℂ) (nt : ψ≠1) (v : AlgebraicClosure ℚ →+* ℂ)
    (u : AlgebraicClosure ℚ →+* PadicComplex (ringChar k)) (j : k →+* dworkResidue (ringChar k)) :
    let p := ringChar k
    letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
    letI : Algebra (ZMod p) k := ZMod.algebra _ _
    ∃ (b : k) (γ : PadicComplex p), b≠0 ∧ ‖γ‖^(p-1)=(p:ℝ)⁻¹ ∧ IsPrimitiveRoot (artinHasseValue p γ) p ∧
      ∀ f : MvPolynomial J k,∃ A : ℕ → AlgebraicClosure ℚ,
        (∀ n,v (A (n+1))=torusExtensionTrace ψ f none (n+1)) ∧
        let q := Fintype.card k
        let d := Fintype.card J
        let G := dworkBaseMultiplier p j b γ f
        (dworkDelta (q:PadicComplex p))^[d] (PowerSeries.mk (dworkFredholmCoeff q G))=
          dworkTraceL (fun n ↦ if Even d then -u (A n) else u (A n)) := by
  let p := ringChar k
  letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  obtain ⟨b,γ,bn,norm,primitive,tr⟩ := dworkTorus_frobenius_trace (J:=J) p ψ nt v u j
  refine ⟨b,γ,bn,norm,primitive,?_⟩
  intro f
  let q := Fintype.card k
  let d := Fintype.card J
  let G := dworkBaseMultiplier p j b γ f
  have common (n : ℕ) : ∃ A : AlgebraicClosure ℚ,v A=torusExtensionTrace ψ f none (n+1) ∧
      u A=((q:PadicComplex p)^(n+1)-1)^d*dworkPowerTrace (dworkFrobenius q G) (n+1) := by
    let F := FiniteField.Extension k p (n+1)
    letI := Fintype.ofFinite F
    letI : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    have rank : Module.finrank k F=n+1 := FiniteField.finrank_extension k p _
    obtain ⟨A,hv,hu⟩ := (tr F f).2
    refine ⟨A,hv,?_⟩
    have size : Fintype.card F=q^(n+1) := by rw [Module.card_eq_pow_finrank (K:=k),rank]
    rw [Nat.cast_sub (show 1≤Fintype.card F from Fintype.card_pos),size,rank,Nat.cast_pow,Nat.cast_one] at hu
    exact hu
  choose a hv hu using common
  let A : ℕ → AlgebraicClosure ℚ := Nat.rec 0 (fun n _ ↦ a n)
  refine ⟨A,hv,?_⟩
  obtain ⟨ρ,pos,small,bound⟩ := dworkBaseMultiplier_decay p j b γ norm f
  apply (dworkFredholm_delta Fintype.one_lt_card pos small bound d).trans
  apply (dworkTraceL_eq_iff _ _).mpr
  intro n
  dsimp only
  rw [show A (n+1)=a n from rfl,hu]

end DimensionGrowth.BettiPhaseGraph
