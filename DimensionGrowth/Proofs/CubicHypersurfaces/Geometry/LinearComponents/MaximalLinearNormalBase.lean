/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryBaseLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineLargeFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry

/-! The high-output branch of the base classification in the count for a maximal linear singular component.
The projective base of the whole system has at most one point off
its base line over the chosen field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {f : ℕ}

/-- For at least six independent outputs an infinite projective base is
a line together with at most one additional point. -/
theorem manyQuaternary_infiniteBase_offLine {M : NormalForms k 4 f}
    (six : 6 ≤ f) (infinite : M.base.Infinite) :
    ∃ U : Submodule k (Vec k 4), finrank k U=2 ∧ linearPoints U⊆M.base ∧
      (M.base \ linearPoints U).Subsingleton := by
  obtain ⟨U,two,base⟩ := manyQuaternary_infiniteBase_line M six infinite
  let j : Fin 6 ↪ Fin f := Fin.castLEEmb six
  let N : NormalForms k 4 6 :=
    ⟨M.outputs ∘ j,fun i ↦ M.quadratic (j i),M.independent.comp j j.injective,M.residual,M.cubic⟩
  have restrict {v} (hv : M.mapValue v=0) : N.mapValue v=0 :=
    funext (fun i ↦ congrFun hv (j i))
  have van (v : Vec k 4) (hv : v∈U) : N.mapValue v=0 := by
    by_cases nz : v=0
    · exact nz ▸ N.quadraticValue_origin
    obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep k v nz
    let p := Projectivization.mk k v nz
    have rep : (a:k) • v = p.rep := eq
    have on : p.rep ∈ U := rep ▸ U.smul_mem (a:k) hv
    have zero := restrict (base (show p∈linearPoints U from on))
    rw [←rep,N.quadraticValue_scale] at zero
    exact (smul_eq_zero.mp zero).resolve_left (pow_ne_zero _ a.ne_zero)
  obtain ⟨w,cover⟩ := sixQuaternary_zeroOffPlane_ray N U two van
  have low : finrank k (k ∙ w) ≤ 1 := by
    by_cases zero : w=0
    · subst w
      rw [Submodule.span_zero_singleton,finrank_bot]
      decide
    · exact (finrank_span_singleton zero).le
  refine ⟨U,two,base,fun p hp q hq ↦ linearPoints_subsingleton_of_small_rank _ low
    ((cover p.rep (restrict hp.1)).resolve_left hp.2) ((cover q.rep (restrict hq.1)).resolve_left hq.2)⟩

/-- These are precisely the high-output cases counted by `Claim.finiteFourNormalBase`,
`Claim.lineAndIsolatedPoints` or `Claim.singleLineSurfaceImage`. No descent assumption on any
individual line is used. -/
theorem manyQuaternary_base_cases (M : NormalForms k 4 f) (six : 6 ≤ f) :
    M.base.Finite ∨ lineAndPoints M.base ∨ singleLine M.base := by
  by_cases finite : M.base.Finite
  · exact Or.inl finite
  obtain ⟨U,two,base,off⟩ := manyQuaternary_infiniteBase_offLine six finite
  by_cases extra : (M.base \ linearPoints U).Nonempty
  · exact Or.inr (Or.inl ⟨U,two,base,off.finite,extra⟩)
  · exact Or.inr (Or.inr ⟨U,two,Set.Subset.antisymm (fun p hp ↦
      Classical.byContradiction (fun h ↦ extra ⟨p,hp,h⟩)) base⟩)

end DimensionGrowth
