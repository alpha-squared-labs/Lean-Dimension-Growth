/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform presentations for Boolean operations, coordinate projections,
and geometric fibres of bounded affine constructible sets. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem complexity.enlarge {n b c : ℕ} {S : Set (Vec k n)} (h : complexity S b)
    (le : b ≤ c) : complexity S c := by
  obtain ⟨dim, parts, len, bounds, eq⟩ := h
  exact ⟨dim.trans le, parts, len.trans le, fun U hu ↦
    ⟨(bounds U hu).1.trans le, fun f hf ↦ ((bounds U hu).2 f hf).trans le⟩, eq⟩

theorem complexity.inter {n b c : ℕ} {S T : Set (Vec k n)} (hS : complexity S b)
    (hT : complexity T c) : complexity (S ∩ T) (b+c+b*c) := by
  obtain ⟨dim, parts, len, bounds, rfl⟩ := hS
  obtain ⟨_, pieces, len', bounds', rfl⟩ := hT
  let charts := parts.flatMap (fun U ↦ pieces.map U.meet)
  have mem (W : Chart k n) : W ∈ charts ↔ ∃ U ∈ parts, ∃ V ∈ pieces, U.meet V = W := by
    simp [charts]
  have size : charts.length = parts.length * pieces.length := by
    dsimp [charts]
    induction parts with
    | nil => simp
    | cons U l ih => simp [Nat.succ_mul, Nat.add_comm]
  refine ⟨by omega, charts, size.le.trans ((Nat.mul_le_mul len len').trans (Nat.le_add_left ..)), ?_, ?_⟩
  · intro W hw
    obtain ⟨U, hu, V, hv, rfl⟩ := (mem W).mp hw
    have both := Chart.bounded_meet (bounds U hu) (bounds' V hv)
    exact ⟨both.1.trans (Nat.le_add_right ..), fun f hf ↦ (both.2 f hf).trans (Nat.le_add_right ..)⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem]
    constructor
    · rintro ⟨⟨U,hu,hx⟩,V,hv,hy⟩
      exact ⟨U.meet V, ⟨U,hu,V,hv,rfl⟩, (U.meet_mem V x).mpr ⟨hx,hy⟩⟩
    · rintro ⟨_,⟨U,hu,V,hv,rfl⟩,hx⟩
      exact ⟨⟨U,hu,((U.meet_mem V x).mp hx).1⟩,V,hv,((U.meet_mem V x).mp hx).2⟩

private theorem chartComplement_complexity {n b : ℕ} {U : Chart k n} (h : U.bounded b) :
    complexity U.carrierᶜ (n+b+1) := by
  let neq (f : Poly k n) : Chart k n := ⟨[],[f]⟩
  let eq (f : Poly k n) : Chart k n := ⟨[f],[]⟩
  refine ⟨by omega, U.equations.map neq ++ U.inequations.map eq, ?_, ?_, ?_⟩
  · simpa only [List.length_append, List.length_map] using h.1.trans (by omega : b ≤ n+b+1)
  · intro W hW
    rcases List.mem_append.mp hW with hf | hf
    · obtain ⟨f,memf,rfl⟩ := List.mem_map.mp hf
      refine ⟨by simp [neq],?_⟩
      simpa [neq] using (h.2 _ (List.mem_append_left _ memf)).trans (by omega : b ≤ n+b+1)
    · obtain ⟨f,memf,rfl⟩ := List.mem_map.mp hf
      refine ⟨by simp [eq],?_⟩
      simpa [eq] using (h.2 _ (List.mem_append_right _ memf)).trans (by omega : b ≤ n+b+1)
  · ext x
    classical
    change ¬ ((∀ P ∈ U.equations, eval x P = 0) ∧ (∀ P ∈ U.inequations, eval x P ≠ 0)) ↔
      ∃ W ∈ U.equations.map neq ++ U.inequations.map eq, x ∈ W.carrier
    rw [not_and_or]
    simp only [not_forall, not_not, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨f,hf,fail⟩ | ⟨f,hf,fail⟩)
      · exact ⟨neq f, Or.inl ⟨f,hf,rfl⟩, by simpa [neq,Chart.carrier] using fail⟩
      · exact ⟨eq f, Or.inr ⟨f,hf,rfl⟩, by simpa [eq,Chart.carrier] using fail⟩
    · rintro ⟨W, ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩, hx⟩
      · exact Or.inl ⟨f,hf,by simpa [neq,Chart.carrier] using hx⟩
      · exact Or.inr ⟨f,hf,by simpa [eq,Chart.carrier] using hx⟩

private def interBudget (n b : ℕ) : ℕ → ℕ
  | 0 => n+1
  | t+1 => b + interBudget n b t + b * interBudget n b t

private theorem complexity_iInter {n b t : ℕ} (S : Fin t → Set (Vec k n))
    (h : ∀ i, complexity (S i) b) : complexity (⋂ i, S i) (interBudget n b t) := by
  induction t with
  | zero =>
    let U : Chart k n := ⟨[],[]⟩
    simpa [interBudget, Chart.carrier, U] using
      (Chart.complexity_carrier (U := U) (b := 0) (by simp [U, Chart.bounded]))
  | succ t ih =>
    rw [show (⋂ i, S i) = S 0 ∩ ⋂ i : Fin t, S i.succ by
      ext x; simp [Fin.forall_fin_succ]]
    exact (h 0).inter (ih (fun i ↦ S i.succ) (fun i ↦ h _))

theorem constructibleComplement_bound (n b : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] (S : Set (Vec k n)), complexity S b → complexity Sᶜ c := by
  refine ⟨(Finset.range (b+1)).sup (interBudget n (n+b+1)), ?_⟩
  intro k _ S hS
  obtain ⟨_, parts, len, bounds, rfl⟩ := hS
  have eq : {x | ∃ U ∈ parts, x ∈ U.carrier}ᶜ = ⋂ i : Fin parts.length, (parts.get i).carrierᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iInter, not_exists, not_and]
    exact ⟨fun h i ↦ h _ (parts.get_mem i), fun h U hu ↦
      (List.mem_iff_get.mp hu).elim (fun i eq ↦ eq ▸ h i)⟩
  rw [eq]
  apply (complexity_iInter _ (fun i ↦ chartComplement_complexity (bounds _ (parts.get_mem i)))).enlarge
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le len))

/-- Projection onto any fixed tuple of coordinates, allowing repetitions. -/
theorem constructibleCoordinateImage_bound (n m b : ℕ) (a : Fin m → Fin n) :
    ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n)), complexity S b →
      complexity ((fun x : Vec k n ↦ x ∘ a) '' S) c := by
  obtain ⟨D, proj⟩ := uniform_coordinate_chart_projection b n m a
  refine ⟨m+b*D, ?_⟩
  intro k _ _ S hS
  obtain ⟨_, parts, len, bounds, rfl⟩ := hS
  let f (x : Vec k n) := x ∘ a
  have eq : f '' {x | ∃ U ∈ parts, x ∈ U.carrier} =
      ⋃ i : Fin parts.length, f '' (parts.get i).carrier := by
    ext y
    constructor
    · rintro ⟨x, ⟨U, hu, hx⟩, rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
      exact Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩
    · intro hy
      obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨x, ⟨parts.get i, parts.get_mem i, hx⟩, rfl⟩
  rw [show (fun x : Vec k n ↦ x ∘ a) = f from rfl, eq]
  exact (complexity_iUnion_fin _ (fun i ↦ proj k _ (bounds _ (parts.get_mem i)))).enlarge
    (Nat.add_le_add_left (Nat.mul_le_mul_right D len) _)

/-- Fixing the first block specializes all chart equations at the same
geometric parameter, preserving the degree and list bounds. -/
theorem complexity.fibre {n m b : ℕ} {S : Set (Vec k (n+m))} (hS : complexity S b) (z : Vec k n) :
    complexity {x : Vec k m | Fin.append z x ∈ S} b := by
  let g : Fin (n+m) → Poly k m := Fin.append (C ∘ z) X
  let U' (U : Chart k (n+m)) : Chart k m := ⟨U.equations.map (aeval g), U.inequations.map (aeval g)⟩
  have evaluation (x : Vec k m) (P : Poly k (n+m)) : eval x (aeval g P) = eval (Fin.append z x) P := by
    change aeval (R := k) x (aeval g P) = _
    rw [comp_aeval_apply, aeval_eq_eval]
    congr 2
    funext i
    cases i using Fin.addCases <;> simp [g]
  obtain ⟨dim, parts, len, bounds, rfl⟩ := hS
  refine ⟨by omega, parts.map U', by simpa using len, ?_, ?_⟩
  · intro V hv
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hv
    refine ⟨by simpa [U'] using (bounds _ hu).1, ?_⟩
    intro f hf
    obtain ⟨P,hp,rfl⟩ : ∃ P ∈ U.equations ++ U.inequations, aeval g P = f := by
      simpa only [U', ← List.map_append, List.mem_map] using hf
    exact (totalDegree_aeval_le (D := 1) P (fun i _ ↦ by cases i using Fin.addCases <;> simp [g])).trans
      ((mul_one _).le.trans ((bounds _ hu).2 P hp))
  · ext x
    simp [U', Chart.carrier, evaluation]

end DimensionGrowth
