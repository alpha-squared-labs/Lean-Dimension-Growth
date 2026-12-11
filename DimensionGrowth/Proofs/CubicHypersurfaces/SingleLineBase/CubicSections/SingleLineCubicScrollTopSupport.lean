/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollExceptionalPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollExceptionalPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollRulings
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! For independent nonzero displacement outputs, an arbitrary retained
nonopposite endpoint mask with a three-dimensional component costs two
base conditions. Failure of its fourth frequency condition costs a third. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4}

private theorem Frame.rulingPair_codim (D : Frame M) : codimAtLeast D.rulingPair 2 := by
  obtain ⟨b,h⟩ := D.rulingPair_constructible
  have cap : dimAtMost D.rulingPair 6 := incidence_dimension_over_head (m:=4) (n:=4) (a:=4) (d:=2) D.rulingPair
    h Set.univ (Or.inr ⟨4,affineDim_univ 4,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _) D.rulingPair_fibre
  exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost cap⟩

omit [IsAlgClosed k] in
private theorem top_dimension {n : ℕ} {S C T : Set (Vec k n)} (h : S⊆T) (top : topComponent S C 3) :
    3≤affineDim T := by
  have sub : C⊆zeroLocus k (vanishingIdeal k T) := fun x hx f hf ↦ top.2.2.2 hx f (vanishingIdeal_anti_mono h hf)
  have cap := affineDim_mono sub
  rw [top.2.2.1,show affineDim (zeroLocus k (vanishingIdeal k T))=affineDim T by
    rw [affineDim,(vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le T)).antisymm (le_vanishingIdeal_zeroLocus _)];rfl] at cap
  exact cap

/-- For the cubic projected image in the single-line count with surface image, on the actual independent
nonzero-output incidence in the original eight displacement and frequency
coordinates, a top component costs two base conditions. Failure of four
independent top directions costs a third, uniformly for every endpoint mask. -/
theorem independentTopSupport [NeZero (2:k)] (three : (3:k)≠0) (shape : M.singleLineCubicImage) :
    ∃ Z₂ Z₃ : Set (Vec k 8),codimAtLeast Z₂ 2 ∧ codimAtLeast Z₃ 3 ∧
      ∀ (p v : Vec k 4),M.mapValue p≠0 → v∉k ∙ M.mapValue p →
      ∀ S C : Set (Vec k (4+2)),S⊆twoEndpointFiber M p v → topComponent S C 3 →
      Fin.append p v∈Z₂ ∧ (Fin.append p v∉Z₃ →
        4≤finrank k (outputDirections (segreEndpointCoefficients M p) C)) := by
  classical
  obtain ⟨D⟩ := frame_of_cubicImage M shape
  obtain ⟨E,small,lines⟩ := D.endpointPencils
  let B := {z∈D.rulingPair | D.horizontal (M.mapValue (front (n:=4) z))=0 ∨ front (n:=4) z∈D.foreignDisplacements}
  refine ⟨E∪D.rulingPair,E∪B,codimAtLeast_union (codim_subset (Set.Subset.refl _) small (by decide)) D.rulingPair_codim,
    codimAtLeast_union small D.exceptionalRulingPairs_codim,?_⟩
  intro p v nz ind S C inside top
  by_cases ex : Fin.append p v∈E
  · exact ⟨Or.inl ex,fun off ↦ (off (Or.inl ex)).elim⟩
  obtain ⟨l,line⟩ := lines p v nz ind ex (top_dimension inside top)
  have h : M.mapValue p∈(D.rulingMap l.rep).range := line ▸ Submodule.subset_span (by simp)
  have vmem : v∈(D.rulingMap l.rep).range := line ▸ Submodule.subset_span (by simp)
  have a : front (n:=4) (Fin.append p v)=p := funext (Fin.append_left p v)
  have b : back (m:=4) (Fin.append p v)=v := funext (Fin.append_right p v)
  have pair : Fin.append p v∈D.rulingPair := by
    change (_≠0 ∧ _);rw [a,b];exact ⟨nz,l.rep,h,vmem⟩
  refine ⟨Or.inr pair,fun off ↦ ?_⟩
  have allowed : ¬(D.horizontal (M.mapValue p)=0 ∨ p∈D.foreignDisplacements) := by
    intro bad;apply off;apply Or.inr
    exact ⟨pair,by rw [a];exact bad⟩
  have live := not_or.mp allowed
  have xl : l.rep∈k ∙ D.baseCoordinate p := by
    by_contra bad;exact live.2 ⟨live.1,l.rep,bad,h⟩
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp xl
  have le : (D.rulingMap l.rep).range≤(D.rulingMap (D.baseCoordinate p)).range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨![u 0*s^2,u 1*s],by rw [←eq,←D.ruling_scale,show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl]⟩
  have same := Submodule.eq_of_le_of_finrank_eq le ((D.ruling_finrank _ l.rep_ne_zero).trans
    (D.ruling_finrank _ (D.base_ne live.1)).symm)
  exact D.naturalRuling_fourDirections (NeZero.ne _) three p v (D.horizontal_value p ▸ live.1) ind (line.trans same) S C inside top

end DimensionGrowth.SingleLineCubicScroll
