/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.SmoothTripleSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.DoublePointSections

/-! The two Jacobian and multiplicity tests in the cubic fourfold count. The count
includes every section whose restricted cubic has a projective singular
curve or a projective triple point. The marked points and the singular
curve are allowed to be geometric over K. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

theorem CardBound.union {α : Type*} {S T : Set α} {a b : ℝ} (hs : CardBound S a) (ht : CardBound T b) :
    CardBound (S ∪ T) (a+b) := by
  refine ⟨hs.1.union ht.1, ?_⟩
  calc ((S ∪ T).ncard : ℝ) ≤ (S.ncard : ℝ) + T.ncard := by exact_mod_cast Set.ncard_union_le S T
    _ ≤ _ := add_le_add hs.2 ht.2

theorem CardBound.subset {α : Type*} {S T : Set α} {a : ℝ} (h : CardBound T a) (sub : S ⊆ T) :
    CardBound S a := ⟨h.1.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub h.1)).trans h.2⟩

/-- Uniform count on the original four row widths for a cubic
fourfold in six variables. The two tests use the Jacobian zero set
and the third power of the point ideal of the restricted equation. -/
theorem grassmannSingularOrTriple_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (∃ f : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 6,
        Function.Injective f ∧ LinearMap.range f = baseSpace U ∧
          ((¬ dimAtMost (singularCone (linearPullback f F)) 1) ∨
           ∃ w ≠ 0, pointOrderAtLeast (linearPullback f F) w 3)) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i)^5 * L 0^2) := by
  classical
  obtain ⟨A, ha, curves⟩ := grassmannPositiveSingular_count K
  obtain ⟨D, hd, ambient⟩ := grassmannOriginalTriple_count K
  obtain ⟨E, he, doubles⟩ := grassmannDoublePoint_count K
  obtain ⟨G, hg, flat⟩ := grassmannFlatTriple_count K
  obtain ⟨H, hh, curved⟩ := grassmannNonflatTriple_count K
  refine ⟨A+D+E+G+H, by linarith, ?_⟩
  intro F L hom irr essential sing hJ small
  have h₁ := curves F L hom irr.ne_zero sing hJ small
  have h₂ := ambient F L hom essential hJ small
  have h₃ := doubles F L hom sing hJ small
  have h₄ := flat F L hom irr (by omega) hJ small
  have h₅ := curved F L hom irr.ne_zero hJ small
  have cost : H * (∏ i, L i)^5 * L 0 ≤ H * (∏ i, L i)^5 * L 0^2 := by
    apply mul_le_mul_of_nonneg_left (le_self_pow₀ hJ (by decide))
    exact mul_nonneg (zero_le_one.trans hh) (pow_nonneg (Finset.prod_nonneg (fun i _ ↦ (zero_le_one.trans hJ).trans (small i))) _)
  have bound := h₁.union (h₂.union (h₃.union (h₄.union (h₅.weaken cost))))
  refine (bound.subset ?_).weaken (le_of_eq ?_)
  · rintro U ⟨⟨f, inj, range, bad⟩, frame⟩
    rcases bad with curve | ⟨w, nw, triple⟩
    · exact Or.inl ⟨⟨f, inj, range, curve⟩, frame⟩
    right
    by_cases high : pointOrderAtLeast F (f w) 3
    · exact Or.inl ⟨⟨f w, range ▸ LinearMap.mem_range_self f w, (map_ne_zero_iff f inj).mpr nw, high⟩, frame⟩
    right
    by_cases low : gradientAt F (f w) = 0
    · have order : pointOrderAtLeast (linearPullback f F) w 2 := Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple
      have on := ((singular_linearPullback_iff f F w).mp ((pointOrder_two_iff_singular ..).mp order)).1
      exact Or.inl ⟨⟨f, inj, range, w, triple, (pointOrder_two_iff_singular ..).mpr
        ⟨on, fun i ↦ congrFun low i⟩, high⟩, frame⟩
    right
    by_cases zero : ∀ v, dot v (gradientAt F (f w)) = 0 → eval v (polar F (f w)) = 0
    · exact Or.inl ⟨⟨f, inj, range, w, nw, triple, low, zero⟩, frame⟩
    push Not at zero
    exact Or.inr ⟨⟨f, inj, range, w, nw, triple, low, zero⟩, frame⟩
  · ring

end DimensionGrowth
