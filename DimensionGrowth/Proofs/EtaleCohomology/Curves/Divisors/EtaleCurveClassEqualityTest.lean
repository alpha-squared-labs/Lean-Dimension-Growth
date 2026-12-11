/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveClassLinearSystems
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedPredicates

/-! Equality of two punctured divisor classes is constructible in arbitrary
ordered affine coordinates. A bounded tuple of extra points represents their
common additive inverse; projecting it out preserves constructibility. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open CurveMarkedPredicates

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C]
  [AlgebraicGeometry.IsNoetherian C] (f : C ⟶ Spec (.of k)) [IsProper f]
  [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
  (o : closedPoints C) {n : ℕ} (point : {x : closedPoints C // x ≠ o} → Vec k n)
local notation "Y" => {x : closedPoints C // x ≠ o}
local notation "q" => divisorParameterClass (ordinaryClosedPrincipalDivisor C dim) o

private theorem principal_appended_test
    (principal : ∀ d, Test point (fun s : Fin d → Y ↦ (q) (∑ i, WeilDivisor.ofPoint (s i).val) = 0))
    {ι : Type} {a : ℕ} (x : Fin a → ι) (d : ℕ) :
    Test point (fun s : ι ⊕ Fin d → Y ↦ (q) ((∑ i, WeilDivisor.ofPoint (s (.inl (x i))).val) +
      ∑ j, WeilDivisor.ofPoint (s (.inr j)).val) = 0) := by
  let rows : Fin (a+d) → ι ⊕ Fin d := Fin.append (Sum.inl ∘ x) Sum.inr
  apply ((principal (a+d)).subst rows).congr
  intro s
  rw [Fin.sum_univ_add]
  simp only [rows,Function.comp_apply,Fin.append_left,Fin.append_right]

include f in
/-- Two lists may use different lengths and select repeated slots in the
ambient tuple. The bound for the new marks depends only on the fixed curve. -/
theorem parameterClassEquality_test (chart : Cut (fun v : Vec k n ↦ v ∈ Set.range point))
    (principal : ∀ d, Test point (fun s : Fin d → Y ↦ (q) (∑ i, WeilDivisor.ofPoint (s i).val) = 0))
    {ι : Type} {a b : ℕ} (x : Fin a → ι) (y : Fin b → ι) :
    Test point (fun s : ι → Y ↦ (q) (∑ i, WeilDivisor.ofPoint (s (x i)).val) =
      (q) (∑ j, WeilDivisor.ofPoint (s (y j)).val)) := by
  obtain ⟨M,criterion⟩ := parameterClass_eq_iff_bounded_complement f dim o
  have one (d : Fin (M+1)) := Test.existsMarks chart
    ((principal_appended_test dim o point principal x d.val).and
      (principal_appended_test dim o point principal y d.val))
  apply (Test.some one).congr
  intro s
  rw [criterion]
  constructor
  · rintro ⟨d,z,left,right⟩
    let t : CurveOrderedDivisor.Tuple o M := ⟨d,z⟩
    refine ⟨CurveOrderedDivisor.divisor o M t,CurveOrderedDivisor.divisor_nonneg o M t,
      ?_,CurveOrderedDivisor.divisor_away o M t,left,right⟩
    rw [CurveOrderedDivisor.divisor_degree]
    exact_mod_cast Nat.le_of_lt_succ d.isLt
  · rintro ⟨D,pos,small,away,left,right⟩
    obtain ⟨⟨d,z⟩,eq⟩ := CurveOrderedDivisor.exists_tuple o M D pos away small
    rw [← eq] at left right
    exact ⟨d,z,left,right⟩

end DimensionGrowth.EtaleCompactSections
