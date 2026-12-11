/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateTraceProduct
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Coordinate-support decomposition of the original extension-field
exponential sums (Adolphson–Sperber, Remark 5 preceding (5.26)). -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k] {d : ℕ}

/-- Set the coordinates outside s to zero. -/
def coordinateSection (s : Finset (Fin d)) (f : Poly k d) : MvPolynomial s k :=
  aeval (fun i ↦ if hi : i∈s then X (⟨i,hi⟩ : s) else 0) f

theorem coordinateSection_degree (s : Finset (Fin d)) (f : Poly k d) :
    (coordinateSection s f).totalDegree≤f.totalDegree := by
  apply totalDegree_aeval_le _ _ f
  intro i
  split_ifs <;> simp

def torusFieldPhaseSum {J : Type} [Fintype J] (ψ : AddChar k ℂ) (f : MvPolynomial J k)
    (u : Option J) (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] : ℂ :=
  ∑ x : J → Eˣ, ψ (Algebra.trace k E (aeval (fun j ↦ (x j : E)) f)) *
    (match u with | none => 1 | some j => (quadraticChar E (x j) : ℂ))

def torusOnSupport (ψ : AddChar k ℂ) (f : Poly k d) (u : Option (Fin d))
    (s : Finset (Fin d)) (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] : ℂ :=
  match u with
  | none => torusFieldPhaseSum ψ (coordinateSection s f) none E
  | some j => if hj : j∈s then torusFieldPhaseSum ψ (coordinateSection s f) (some ⟨j,hj⟩) E else 0

/-- A coordinate Kummer factor kills precisely the strata that omit this
coordinate, before any L-function or absolute-value estimate. -/
theorem affineFieldPhaseSum_eq_tori (ψ : AddChar k ℂ) (f : Poly k d) (u : Option (Fin d))
    (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] :
    affineFieldPhaseSum ψ f u E=∑ s : Finset (Fin d), torusOnSupport ψ f u s E := by
  let supp (x : Fin d → E) := univ.filter (fun i ↦ x i≠0)
  let weight (x : Fin d → E) : ℂ := ψ (Algebra.trace k E (aeval x f)) *
    (match u with | none => 1 | some i => (quadraticChar E (x i):ℂ))
  change ∑ x,weight x=_
  have cover (x : Fin d → E) (_ : x∈univ) : supp x∈univ := mem_univ _
  rw [←sum_fiberwise_of_maps_to cover weight]
  apply sum_congr rfl
  intro s _
  let embed (y : s → Eˣ) (i : Fin d) : E := if hi : i∈s then (y ⟨i,hi⟩:E) else 0
  have support (y : s → Eˣ) : supp (embed y)=s := by
    ext i; by_cases hi : i∈s <;> simp [supp,embed,hi]
  have nonzero (x : Fin d → E) (hx : supp x=s) (j : s) : x j≠0 := by
    have h : j.val∈supp x := hx ▸ j.property
    exact (mem_filter.mp h).2
  let restrict (x : Fin d → E) (hx : supp x=s) (j : s) : Eˣ := Units.mk0 (x j) (nonzero x hx j)
  have inverse (x : Fin d → E) (hx : supp x=s) : embed (restrict x hx)=x := by
    funext i
    by_cases hi : i∈s
    · simp [embed,restrict,hi]
    · have z : x i=0 := by by_contra live; exact hi (hx ▸ mem_filter.mpr ⟨mem_univ i,live⟩)
      simp [embed,hi,z]
  have fibre : (∑ x ∈ univ.filter (fun x ↦ supp x=s),weight x)=∑ y : s → Eˣ,weight (embed y) := by
    apply sum_bij' (fun x hx ↦ restrict x (mem_filter.mp hx).2) (fun y _ ↦ embed y)
      (fun _ _ ↦ mem_univ _) (fun y _ ↦ mem_filter.mpr ⟨mem_univ _,support y⟩)
    · intro x hx; exact inverse x (mem_filter.mp hx).2
    · intro y _; funext j; apply Units.ext; simp [restrict,embed,j.property]
    · intro x hx; rw [inverse x (mem_filter.mp hx).2]
  rw [fibre]
  have val (y : s → Eˣ) : aeval (fun i ↦ (y i:E)) (coordinateSection s f)=aeval (embed y) f := by
    unfold coordinateSection
    rw [comp_aeval_apply]
    apply congrArg (fun z : Fin d → E ↦ aeval z f)
    funext i; by_cases hi : i∈s <;> simp [embed,hi]
  cases u with
  | none => simp only [torusOnSupport,torusFieldPhaseSum,weight,val]
            exact sum_congr (by ext; simp) (fun _ _ ↦ rfl)
  | some j =>
    by_cases hj : j∈s
    · simp [torusOnSupport,torusFieldPhaseSum,weight,val,embed,hj]
      exact sum_congr (by ext; simp) (fun _ _ ↦ rfl)
    · simp [torusOnSupport,weight,embed,hj]

variable [Fintype k]

def torusExtensionTrace {J : Type} [Fintype J] (ψ : AddChar k ℂ) (f : MvPolynomial J k) (u : Option J) : ℕ → ℂ
  | 0 => 0
  | n+1 =>
    let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    let E := FiniteField.Extension k (ringChar k) (n+1)
    let := Fintype.ofFinite E
    torusFieldPhaseSum ψ f u E

def coordinateTorusTrace (ψ : AddChar k ℂ) (f : Poly k d) (u : Option (Fin d)) (s : Finset (Fin d)) : ℕ → ℂ :=
  match u with
  | none => torusExtensionTrace ψ (coordinateSection s f) none
  | some j => if hj : j∈s then torusExtensionTrace ψ (coordinateSection s f) (some ⟨j,hj⟩) else 0

theorem affineExtensionTrace_eq_tori (ψ : AddChar k ℂ) (f : Poly k d) (u : Option (Fin d)) :
    affineExtensionTrace ψ f u=∑ s : Finset (Fin d),coordinateTorusTrace ψ f u s := by
  funext n
  rw [Finset.sum_apply]
  cases n with
  | zero =>
    symm
    apply sum_eq_zero
    intro s _
    cases u with
    | none => rfl
    | some j => by_cases hj : j∈s <;> simp [coordinateTorusTrace,hj,torusExtensionTrace]
  | succ n =>
    let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    let E := FiniteField.Extension k (ringChar k) (n+1)
    let := Fintype.ofFinite E
    change affineFieldPhaseSum ψ f u E=_
    rw [affineFieldPhaseSum_eq_tori]
    apply sum_congr rfl; intro s _
    cases u with
    | none => rfl
    | some j => by_cases hj : j∈s <;> simp [torusOnSupport,coordinateTorusTrace,torusExtensionTrace,hj,E]

end DimensionGrowth.BettiPhaseGraph
