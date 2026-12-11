/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceTensorDegree
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiToricSectionBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Separated additive phases, including all linear phases, have the correct
toric Euler-degree bound in arbitrary dimension with the original coordinate
character. Each variable contributes its actual one-dimensional L-function. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k J : Type} [Field k] [Fintype J]

def separatedPhase (g : J → Poly k 1) : MvPolynomial J k := ∑ i,rename (fun _ : Fin 1 ↦ i) (g i)

private def coordinateSign (u : Option J) (i : J) : Option (Fin 1) :=
  if u=some i then some 0 else none

private theorem fieldProduct (ψ : AddChar k ℂ) (g : J → Poly k 1) (u : Option J) (E : Type)
    [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] :
    torusFieldPhaseSum ψ (separatedPhase g) u E=∏ i,torusFieldPhaseSum ψ (g i) (coordinateSign u i) E := by
  classical
  let χ (u : Option J) (x : J → Eˣ) : ℂ := match u with | none => 1 | some j => (quadraticChar E (x j):ℂ)
  let w (i : J) (t : Eˣ) : ℂ := ψ (Algebra.trace k E (aeval (fun _ : Fin 1 ↦ (t:E)) (g i))) *
    (if u=some i then (quadraticChar E t:ℂ) else 1)
  have line (i : J) : torusFieldPhaseSum ψ (g i) (coordinateSign u i) E=∑ t,w i t := by
    let : DecidableEq (Fin 1) := fun a b ↦ Classical.propDecidable (a=b)
    unfold torusFieldPhaseSum
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Eˣ) _ (w i) ?_
    intro x
    have fixed : (fun j ↦ (x j:E))=(fun _ : Fin 1 ↦ (x default:E)) :=
      funext fun j ↦ congrArg (fun j ↦ (x j:E)) (Subsingleton.elim j default)
    by_cases hit : u=some i <;> simp [w,coordinateSign,hit,fixed,Equiv.funUnique]
  simp_rw [line]
  rw [prod_univ_sum]
  have grid : Fintype.piFinset (fun _ : J ↦ (univ : Finset Eˣ))=univ := by ext; simp
  rw [grid]
  apply sum_congr (by ext; simp)
  intro x _
  have phase : aeval (fun j ↦ (x j:E)) (separatedPhase g)=∑ i,aeval (fun _ : Fin 1 ↦ (x i:E)) (g i) := by
    simp [separatedPhase,aeval_rename,Function.comp_def]
  have add (s : Finset J) (p : J → k) : ψ (∑ i∈s,p i)=∏ i∈s,ψ (p i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
  have sign : χ u x=∏ i,if u=some i then (quadraticChar E (x i):ℂ) else 1 := by
    cases u with
    | none => simp [χ]
    | some j => simp [χ,eq_comm (a:=j)]
  change ψ (Algebra.trace k E (aeval (fun j ↦ (x j:E)) (separatedPhase g)))*χ u x=_
  rw [phase,map_sum,add,sign,←prod_mul_distrib]

/-- Arithmetic Euler degrees of sums of univariate polynomials on a torus.
The individual degrees may differ, and the signed coordinate occurs once. -/
theorem separatedTorus_eulerDegree [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (D : ℕ) (large : D < ringChar k) (g : J → Poly k 1) (u : Option J) (deg : ∀ i,(g i).totalDegree≤D) :
    PhaseEulerDegreeBound (torusExtensionTrace ψ (separatedPhase g) u)
      ((if u.isSome then D+2 else D)^(Fintype.card J)) := by
  let S i := torusExtensionTrace ψ (g i) (coordinateSign u i)
  let B := if u.isSome then D+2 else D
  have row (i : J) : PhaseEulerDegreeBound (S i) B := by
    have est := lineTorus_eulerDegree k ψ nt odd D large (Fin 1) (by simp) (g i) (coordinateSign u i) (deg i)
    apply est.congr_pos (fun _ ↦ rfl)
    cases u with
    | none => simp [coordinateSign,B]
    | some j => by_cases hit : j=i <;> simp [coordinateSign,hit,B]
  have bound := PhaseEulerDegreeBound.prod univ S (fun _ ↦ B) (fun i _ ↦ row i)
  apply bound.congr_pos _ (by simp [B])
  intro n
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k (ringChar k) (n+1)
  let := Fintype.ofFinite E
  rw [Finset.prod_apply]
  exact (fieldProduct ψ g u E).symm

end DimensionGrowth.BettiPhaseGraph
