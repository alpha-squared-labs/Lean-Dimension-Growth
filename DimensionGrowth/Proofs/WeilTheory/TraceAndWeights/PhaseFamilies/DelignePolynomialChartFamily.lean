/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneParameterPolynomialLift
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Polynomial families realizing a closed presentation at a chosen parameter.
The unit is required to be nonzero throughout the total family. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open scoped Classical
variable {k : Type} [Field k] {m n : ℕ}
variable (eqs : List (Poly k (m+n))) (P U : Poly k (m+n))

def polynomialChartPhase : Phase k m n where
  domain z := {y | (∀ q ∈ eqs, eval (Fin.append z y) (geometric q) = 0) ∧
    eval (Fin.append z y) (geometric U) ≠ 0}
  value z y := eval (Fin.append z y) (geometric P)
  unit z y := eval (Fin.append z y) (geometric U)

theorem polynomialChartPhase_definedOver : (polynomialChartPhase eqs P U).definedOver := by
  intro σ z y
  have conj (q : Poly k (m+n)) :
      eval (Fin.append (extendVec σ.toRingHom z) (extendVec σ.toRingHom y)) (geometric q) =
        σ (eval (Fin.append z y) (geometric q)) := by
    have coords : Fin.append (extendVec σ.toRingHom z) (extendVec σ.toRingHom y) =
        extendVec σ.toRingHom (Fin.append z y) := by
      funext i
      cases i using Fin.addCases <;> simp [extendVec]
    rw [coords]
    have fixed : σ.toRingHom.comp (algebraMap k (Alg k)) = algebraMap k (Alg k) :=
      RingHom.ext fun a ↦ σ.commutes a
    have h := MvPolynomial.map_eval σ.toRingHom (Fin.append z y) (geometric q)
    rw [geometric,map_map,fixed] at h
    exact h.symm
  exact ⟨by simp only [polynomialChartPhase,Set.mem_ofPred_eq,conj,ne_eq,map_eq_zero], fun _ ↦ ⟨conj P,conj U⟩⟩

theorem polynomialChartPhase_bounded : ∃ b, (polynomialChartPhase eqs P U).bounded b := by
  let K := Alg k
  let W : Chart K (m+n) := ⟨eqs.map geometric,[geometric U]⟩
  have domain : joint (polynomialChartPhase eqs P U).domain = W.carrier := by
    ext x
    change ((∀ q ∈ eqs, eval (Fin.append (front x) (back x)) (geometric q) = 0) ∧
      eval (Fin.append (front x) (back x)) (geometric U) ≠ 0) ↔ _
    rw [show Fin.append (front (m:=m) (n:=n) x) (back x) = x from Fin.append_castAdd_natAdd]
    simp [W,Chart.carrier]
    rfl
  obtain ⟨b,hb⟩ := W.exists_bound
  have cx := Chart.complexity_carrier hb
  let d := max (geometric P).totalDegree (geometric U).totalDegree
  obtain ⟨B,graphs⟩ := polynomialGraph_complexity (m+n) (m+n+b+1) d
  let bound := max (m+n+b+1) B
  have value (q : Poly k (m+n)) (x : Vec K (m+n)) :
      eval (Fin.append (front (m:=m) (n:=n) x) (back x)) (geometric q) = eval x (geometric q) := by
    rw [show Fin.append (front (m:=m) (n:=n) x) (back x) = x from Fin.append_castAdd_natAdd]
  refine ⟨bound,?_⟩
  unfold Phase.bounded
  rw [domain]
  change complexity _ _ ∧ complexity (functionGraph W.carrier (fun x ↦ eval (Fin.append (front x) (back x)) (geometric P))) _ ∧
    complexity (functionGraph W.carrier (fun x ↦ eval (Fin.append (front x) (back x)) (geometric U))) _ ∧
    regOn W.carrier (fun x ↦ eval (Fin.append (front x) (back x)) (geometric P)) ∧
    regOn W.carrier (fun x ↦ eval (Fin.append (front x) (back x)) (geometric U)) ∧ _
  simp_rw [value]
  refine ⟨cx.enlarge (le_max_left ..),(graphs K W.carrier _ cx (le_max_left ..)).enlarge (le_max_right ..),
    (graphs K W.carrier _ cx (le_max_right ..)).enlarge (le_max_right ..),polynomialRegOn W.carrier _,
    polynomialRegOn W.carrier _,fun x hx ↦ ?_⟩
  change eval (Fin.append (front (m:=m) (n:=n) x) (back x)) (geometric U) ≠ 0
  rw [value U]
  exact hx.2 _ (List.mem_singleton_self _)

end DimensionGrowth.Deligne
