/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.GenericFourfoldPlanes
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The points where the geometric plane-incidence fibre fails the
six-plane bound all lie in one proper projective hypersurface section.
Its degree budget counts the original rational points uniformly over
an arbitrary number field, including components defined only over an
extension. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The entire proper cut of bounded degree has the required point
bound even when its equations have geometric coefficients. -/
theorem properCubicSection_height_count (K : Type) [Field K] [NumberField K] (d D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Poly (Alg K) (d+3)) (r : ℕ), F.IsHomogeneous 3 → Irreducible F →
      G.IsHomogeneous r → 0 < r → r ≤ D → ¬ F ∣ G → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {p : Point K (d+3) | let x := extendVec (algebraMap K (Alg K)) p.rep
        eval x F = 0 ∧ eval x G = 0} B) (C*B^(d+1)) := by
  obtain ⟨C, pos, count⟩ := geometricCover_height_bound K (d+3) (D*3)
  refine ⟨C, pos, ?_⟩
  intro F G r hom irr hg hr small proper B hB
  let I := Ideal.span {F}
  have hn : G ∉ I := fun h ↦ proper (Ideal.mem_span_singleton.mp h)
  obtain ⟨l, total, good, covers⟩ := properSection_components I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) hg hn hr
  refine count (Alg K) _ (d+1) (by omega) l (total.trans (Nat.mul_le_mul_right 3 small)) ?_ ?_ B hB
  · intro t ht
    obtain ⟨_, prime, dim, positive, degree⟩ := good t ht
    exact ⟨prime, degree, positive, dim.le⟩
  · rintro p ⟨onF, onG⟩
    let x := extendVec (algebraMap K (Alg K)) p.rep
    have nx : x ≠ 0 := fun h ↦ p.rep_ne_zero
      (funext fun i ↦ (algebraMap K (Alg K)).injective ((congrFun h i).trans (map_zero _).symm))
    refine (covers x nx).mp ((mem_zeroLocus_principalSection I G x).mpr ⟨?_, onG⟩)
    rw [show I = Ideal.span {F} from rfl, zeroLocus_span]
    simpa only [Set.mem_ofPred_eq, Set.forall_mem_singleton, MvPolynomial.aeval_eq_eval] using onF

theorem properCubicFourfoldSection_height_count (K : Type) [Field K] [NumberField K] (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Poly (Alg K) 6) (r : ℕ), F.IsHomogeneous 3 → Irreducible F →
      G.IsHomogeneous r → 0 < r → r ≤ D → ¬ F ∣ G → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {p : Point K 6 | let x := extendVec (algebraMap K (Alg K)) p.rep
        eval x F = 0 ∧ eval x G = 0} B) (C*B^4) :=
  properCubicSection_height_count K 3 D

/-- Over every fixed number field, the points of the cubic lying on
more than six geometric planes (including infinite fibres) already
contribute O_K(B⁴) to the fourfold estimate. -/
theorem cubicFourfold_exceptionalPlanePoints (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {p : Point K 6 | let x := extendVec (algebraMap K (Alg K)) p.rep
        eval x F = 0 ∧ ¬ ((fourfoldPlanesThrough F x).Finite ∧ (fourfoldPlanesThrough F x).ncard ≤ 6)} B)
        (C*B^4) := by
  obtain ⟨C, pos, count⟩ := properCubicFourfoldSection_height_count K 6935
  refine ⟨C, pos, ?_⟩
  intro F hom irr rank sing B hB
  obtain ⟨r, G, hr, small, hg, proper, fibres⟩ := cubicFourfold_genericPlanes hom irr rank sing
  obtain ⟨finite, bound⟩ := count F G r hom irr hg hr small proper B hB
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ finite)).trans bound⟩
  rintro p ⟨⟨onF, bad⟩, height⟩
  exact ⟨⟨onF, by_contra fun h ↦ bad (fibres _ onF h)⟩, height⟩

end DimensionGrowth
