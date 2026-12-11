/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionVertexChart

/-! A single bounded-complexity cover for the exceptional surface
sections, usable in both the original and the dual Grassmannian. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- For an integral cubic in n≥6 variables with at least five effective
variables and singular cone of dimension at most n−3, all bad rank-four
sections lie in a uniformly bounded locus of codimension at least two. -/
theorem badSurfaceChartCover_general (s : ℕ) : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k (s+6)) (e : Fin 4 ⊕ Fin (s+2) ≃ Fin (s+6)), F.IsHomogeneous 3 → Irreducible F →
    5 ≤ effective F → dimAtMost (singularCone F) ((s+3:ℕ):ℤ) →
    ∃ Y : Set (Vec k (4*(s+2))), complexity Y b ∧ dimAtMost Y ((4*(s+2)-2:ℕ):ℤ) ∧
      ∀ W, badSurfaceSection F (chartSection e W) → W ∈ Y := by
  classical
  obtain ⟨b₁, singularCover⟩ := singularCurveSection_chartCover (max (s+6+1) 3) (s+2) (s+6) (by omega)
  obtain ⟨b₂, tangentCover⟩ := smoothTangencySection_chartCover (s+5) (s+1) (by omega)
  obtain ⟨b₃, doubleCover⟩ := doublePointSection_chartCover (s+6) (s+1)
  obtain ⟨b₄, flatCover⟩ := flatTripleSection_chartCover (s+4) (s+1) (by omega)
  obtain ⟨b₅, curvedCover⟩ := nonflatTripleSection_chartCover (s+5) s (by omega)
  obtain ⟨b₀,vertexCover⟩ := sectionMeetingSubspace_chartCover (s+6) (s+2) (by omega)
  refine ⟨b₁ + (b₂ + (b₀ + (b₃ + (b₄ + b₅)))), ?_⟩
  intro k _ _ _ F e hom irr essential sing
  obtain ⟨S, cs, ds, incS⟩ := singularCover k (singularChart F) e (singularChart_bounded_general hom.totalDegree_le)
    (singularChart_carrier F ▸ sing)
  obtain ⟨T, ct, dt, incT⟩ := tangentCover k F e irr.ne_zero hom.totalDegree_le
  let kernel := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))
  have size : Module.finrank k kernel ≤ s+2-1 := by
    have eq : effective F + Module.finrank k kernel = s+6 := (vertex_kernel_rank F).2
    omega
  obtain ⟨V,cv,dv,incV⟩ := vertexCover k kernel e size
  obtain ⟨D, cd, dd, incD⟩ := doubleCover k F e hom sing
  obtain ⟨A, ca, da, incA⟩ := flatCover k F e hom irr (by omega)
  obtain ⟨B, cb, db, incB⟩ := curvedCover k F e hom irr.ne_zero
  have dimB : dimAtMost B ((4*(s+2)-2:ℕ):ℤ) := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost db).trans (by exact_mod_cast (show 4*(s+2)-3 ≤ 4*(s+2)-2 by omega)))
  refine ⟨S ∪ (T ∪ (V ∪ (D ∪ (A ∪ B)))), complexity_union_add cs (complexity_union_add ct
    (complexity_union_add cv (complexity_union_add cd (complexity_union_add ca cb)))),
    dimAtMost_union ds (dimAtMost_union dt (dimAtMost_union dv (dimAtMost_union dd (dimAtMost_union da dimB)))), ?_⟩
  rintro W ⟨f, inj, range, bad⟩
  dsimp only at bad
  rw [← cubicSurface_section_criteria (homogeneous_linearPullback f hom), not_and_or, not_not] at bad
  rcases bad with curve | ⟨w, nw, triple⟩
  · rcases positiveSingularSection_alternative f inj hom curve with singular | smooth
    · left
      apply incS
      rwa [singularChart_carrier, ← range]
    · right; left
      apply incT
      intro dim
      apply smooth (dimAtMost_subset ?_ dim)
      rintro x ⟨nx, on, ng, mem, orth⟩
      exact ⟨nx, on, ng, range.le mem, (chartInHyperplane_iff ..).mpr fun y hy ↦ orth y (range.ge hy)⟩
  right; right
  let x := f w
  have nx : x ≠ 0 := (map_ne_zero_iff f inj).mpr nw
  have mem : x ∈ chartSection e W := range.le (LinearMap.mem_range_self f w)
  by_cases high : pointOrderAtLeast F x 3
  · have inKernel : x ∈ kernel := by
      change x ∈ (kernel : Set _)
      rw [← show vertex F = (kernel : Set _) from (vertex_kernel_rank F).1]
      exact (cubicTriplePoint_iff_vertex hom x).mp high
    exact Or.inl (incV W x nx inKernel mem)
  right
  have order : pointOrderAtLeast (linearPullback f F) w 2 := Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple
  obtain ⟨on, orth⟩ := (singular_linearPullback_iff f F w).mp ((pointOrder_two_iff_singular ..).mp order)
  have tangent := (chartInHyperplane_iff e W (gradientAt F x)).mpr fun y hy ↦ orth y (range.ge hy)
  have van := ((sectionTriplePoint_iff_sectionVertex f hom w).mp triple).2
  have polar (y) (hy : y ∈ chartSection e W) : eval y (DimensionGrowth.polar F x) = 0 := van y (range.ge hy)
  by_cases zero : gradientAt F x = 0
  · exact Or.inl (incD W x ⟨on, fun i ↦ congrFun zero i⟩ (fun h ↦ high ((cubicTriplePoint_iff_vertex hom x).mpr h))
      mem polar)
  right
  by_cases flat : ∀ v, dot v (gradientAt F x) = 0 → eval v (DimensionGrowth.polar F x) = 0
  · exact Or.inl (incA W x nx on zero mem tangent flat)
  push Not at flat
  exact Or.inr (incB W x nx on zero mem tangent polar flat)

/-- A geometric exceptional section lies in a chart locus of dimension
at most six. The complexity bound is fixed before the field and cubic. -/
theorem badSurfaceChartCover : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k 6) (e : Fin 4 ⊕ Fin 2 ≃ Fin 6), F.IsHomogeneous 3 → Irreducible F →
    5 ≤ effective F → dimAtMost (singularCone F) 3 →
    ∃ Y : Set (Vec k 8), complexity Y b ∧ dimAtMost Y 6 ∧
      ∀ W, badSurfaceSection F (chartSection e W) → W ∈ Y := badSurfaceChartCover_general 0

end DimensionGrowth
