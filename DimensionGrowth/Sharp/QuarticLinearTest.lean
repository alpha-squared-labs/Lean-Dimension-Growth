/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalLines
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

def hasLineFactor (F : Poly k n) (h : Vec k n) :=
  ∃ S : Submodule k (Vec k n), finrank k S = 2 ∧ h ∈ S ∧ contained F S

def spread (U : Ultrafilter ι) (g : ι → Vec k n) :=
  ∀ T : Submodule k (Vec k n), T ≠ ⊤ → ∀ᶠ i in U, g i ∉ T

theorem excludesLine [Infinite k] {F : Poly k n} (irr : Irreducible F)
    (lo : 2 ≤ F.totalDegree) (size : F.totalDegree+4 ≤ n)
    {g : ι → Vec k n} (esc : spread U g) : ∀ᶠ i in U, ¬ hasLineFactor F (g i) := by
  apply (U.em _).resolve_left
  intro many
  let B (i) := if h : hasLineFactor F (g i) then h.choose else ⊥
  have good : ∀ᶠ i in U, finrank k (B i) = 2 ∧ g i ∈ B i ∧ contained F (B i) := by
    filter_upwards [many] with i hi
    have e : B i = hi.choose := dite_eq_left hi
    rw [e]
    exact hi.choose_spec
  have rich : broad U B := by
    intro T ne
    filter_upwards [good,esc T ne] with i hi h
    exact fun sub ↦ h (sub hi.2.1)
  have van := good.mono (fun _ hi ↦ hi.2.2)
  apply Result.sharpDivisorDescent F.totalDegree n size U B F _ le_rfl irr.ne_zero van
  cases n with
  | zero => omega
  | succ n => exact noCommon irr lo (by omega) rich (good.mono fun _ hi ↦ hi.1) van

theorem lineFromRows [Infinite k] {F : Poly k (m+1)} {h : Vec k (m+1)} (nh : h ≠ 0)
    {L : Vec k m →ₗ[k] Vec k (m+1)} (ran : L.range = (dotProductEquiv k _ h).ker)
    (sur : Function.Surjective (dualRows L)) (ker : (dualRows L).ker = k ∙ h) (a : Vec k m)
    (na : a ≠ 0) (dvd : linForm a ∣ linearPullback L F) : hasLineFactor F h := by
  obtain ⟨b,rfl⟩ := sur a
  have nb : b ∉ k ∙ h := by rw [←ker];exact na
  let S := (k ∙ h) ⊔ (k ∙ b)
  have sh : h ∈ S := (le_sup_left : k ∙ h ≤ S) (Submodule.mem_span_singleton_self _)
  have sb : b ∈ S := (le_sup_right : k ∙ b ≤ S) (Submodule.mem_span_singleton_self _)
  refine ⟨S,twoSpan nh nb,sh,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ : x ∈ L.range := by rw [ran];exact hx h sh
  obtain ⟨P,eq⟩ := dvd
  rw [←eval_linearPullback,eq,map_mul,evLin,dualDot,hx b sb,zero_mul]


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest

def Claim.quarticLinearTest : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι} {g : ι → Vec k n}
    {F : Poly k n}, 8 ≤ n → F.IsHomogeneous 4 → Irreducible F → spread U g →
      ∀ᶠ i in U, ¬ hasLineFactor F (g i)

theorem Result.quarticLinearTest : Claim.quarticLinearTest := by
  intro k _ _ n ι U g F hn hom irr esc
  have deg := hom.totalDegree irr.ne_zero
  exact excludesLine irr (by omega) (by omega) esc

end DimensionGrowth
