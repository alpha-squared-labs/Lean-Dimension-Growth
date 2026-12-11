/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMatrixSurface

/-! Classification of the codimension-two cubic case of minimal degree,
including cones over lower-dimensional scrolls. The only remaining
branch of the general classification has positive projective dimension
at least two and degree at least four. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

private theorem cubic_of_columnAlternatives {S : Set (Vec k ((d+1)+3))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (degree : coneDegree S (d+1) 3)
    (base : ∀ B : Set (Vec k (d+3)), closedCone B → (vanishingIdeal k B).IsPrime → Submodule.span k B=⊤ →
      coneDegree B d 3 → scroll B)
    (full : ∀ H : Vec k ((d+1)+3) →ₗ[k] Matrix (Fin 2) (Fin 3) k, Function.Injective H →
      (∀ x∈S,∀ i j,H x 0 i*H x 1 j=H x 0 j*H x 1 i) → scroll S) : scroll S := by
  obtain ⟨H,rank,stable⟩ := minimalCubic_columnFrame closed prime span degree
  by_cases inj : Function.Injective H
  · exact full H inj rank
  have nonzero : H.ker≠⊥ := fun h ↦ inj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp nonzero
  obtain ⟨B,cl,p,sp,deg,lift⟩ := spanningCone_splitVertex (n:=d+3) closed prime span degree v nv
    (fun a ↦ stable _ (H.ker.smul_mem a hv))
  exact lift (base B cl p sp deg)

/-- Every nondegenerate integral cubic surface in P⁴ is a scroll,
including the cone over the rational normal cubic. -/
theorem minimalCubic_surface_scroll {S : Set (Vec k 5)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (degree : coneDegree S 2 3) :
    scroll S := by
  apply cubic_of_columnAlternatives (d:=1) closed prime span degree
  · intro B cl p sp deg
    exact minimalDegree_curve_scroll cl p sp deg (by decide) rfl
  · intro H inj rank
    exact cubicSurface_of_injectiveColumns closed.1 prime span
      (coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal closed prime span (by decide)) degree) H inj rank

/-- Every nondegenerate integral cubic threefold in P⁵ is a scroll,
including those with a nontrivial vertex. -/
theorem minimalCubic_threefold_scroll {S : Set (Vec k 6)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (degree : coneDegree S 3 3) :
    scroll S := by
  apply cubic_of_columnAlternatives (d:=2) closed prime span degree
  · intro B cl p sp deg
    exact minimalCubic_surface_scroll cl p sp deg
  · intro H inj rank
    exact cubicThreefold_of_injectiveColumns closed.1
      (coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal closed prime span (by decide)) degree) H inj rank

/-- The integral spanning varieties of degree three and codimension two
are rational normal scrolls in every projective dimension. -/
theorem minimalDegree_cubic_scroll {S : Set (Vec k (d+3))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (degree : coneDegree S d 3) :
    scroll S := by
  by_cases low : d≤1
  · interval_cases d
    · have imposs := minimalDegree_zeroDimensional closed prime span degree (by decide)
      omega
    · exact minimalDegree_curve_scroll closed prime span degree (by decide) rfl
  apply minimalCubic_scroll_of_surfaceThreefold _ d S closed prime span degree (by omega)
  intro t ht mt B cl p sp deg
  interval_cases t
  · exact minimalCubic_surface_scroll cl p sp deg
  · exact minimalCubic_threefold_scroll cl p sp deg

/-- The only branch of MIN still requiring a classification is
projective dimension at least two and degree at least four. -/
theorem minimalDegree_of_higherDegreeClassification
    (higher : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d δ →
      d+δ=n → 2≤d → 4≤δ → scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_higherDimensionalClassification
  intro k _ _ _ n d δ S cl p sp deg size dim hd
  by_cases three : δ=3
  · subst δ n
    exact Or.inl (minimalDegree_cubic_scroll cl p sp deg)
  exact higher k n d δ S cl p sp deg size dim (by omega)

end DimensionGrowth
