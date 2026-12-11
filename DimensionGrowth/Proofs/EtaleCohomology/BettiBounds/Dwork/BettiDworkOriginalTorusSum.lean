/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusCharacter
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-! Artin–Hasse products over the individual monomials of the input
polynomial realize the actual complex torus sum, in every finite extension. -/
@[expose] public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

variable {k J : Type} [Field k] [Fintype k] [Fintype J]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
variable {F : Type} [Field F] [Fintype F] [Algebra k F] [Algebra (ZMod p) F]
  [IsScalarTower (ZMod p) k F] [CharP F p]

def dworkTorusMonomial (f : MvPolynomial J k) (x : J → Fˣ) (w : J →₀ ℕ) : F :=
  algebraMap k F (f.coeff w)*∏ i,(x i:F)^w i

theorem dworkTorus_sum_realizations (ψ : AddChar k ℂ) (nt : ψ≠1) (v : AlgebraicClosure ℚ →+* ℂ)
    (u : AlgebraicClosure ℚ →+* PadicComplex p) :
    ∃ (b : k) (γ : PadicComplex p),b≠0 ∧ ‖γ‖^(p-1)=(p:ℝ)⁻¹ ∧ IsPrimitiveRoot (artinHasseValue p γ) p ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra k F] [Algebra (ZMod p) F]
      [IsScalarTower (ZMod p) k F] [CharP F p] (j : F →+* dworkResidue p)
      (f : MvPolynomial J k), ∃ A : AlgebraicClosure ℚ,
        v A=torusFieldPhaseSum ψ f none F ∧
        u A=∑ x : J → Fˣ,∏ w ∈ f.support,∏ i : Fin (Module.finrank (ZMod p) F),
          artinHasseValue p (γ*(dworkTeichLift p j
            (algebraMap k F b*dworkTorusMonomial f x w):PadicComplex p)^(p^i.val)) := by
  obtain ⟨b,z,γ,bn,_,norm,primitive,field⟩ := dworkTorus_character_realizations p ψ nt v u
  refine ⟨b,γ,bn,norm,primitive,?_⟩
  intro F _ _ _ _ _ _ j f
  let t (c : F) := z^(Algebra.trace (ZMod p) F (algebraMap k F b*c)).val
  let S (x : J → Fˣ) := ∏ w ∈ f.support,t (dworkTorusMonomial f x w)
  refine ⟨∑ x,S x,?_,?_⟩
  · rw [map_sum]
    unfold torusFieldPhaseSum
    apply sum_congr rfl
    intro x _
    simp only [S,map_prod,mul_one]
    have atPoint (w : J →₀ ℕ) : v (t (dworkTorusMonomial f x w))=ψ (Algebra.trace k F (dworkTorusMonomial f x w)) :=
      (field F j _).1
    simp only [atPoint]
    have add (s : Finset (J →₀ ℕ)) (c : (J →₀ ℕ) → k) : ψ (∑ w∈s,c w)=∏ w∈s,ψ (c w) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert w s hw ih => rw [sum_insert hw,prod_insert hw,AddChar.map_add_eq_mul,ih]
    rw [←add,←map_sum]
    exact congrArg (fun a ↦ ψ (Algebra.trace k F a)) (eval₂_eq' (algebraMap k F) (fun i ↦ (x i:F)) f).symm
  · rw [map_sum]
    apply sum_congr rfl
    intro x _
    simp only [S,map_prod]
    exact prod_congr rfl (fun w _ ↦ (field F j (dworkTorusMonomial f x w)).2)

end DimensionGrowth.BettiPhaseGraph
