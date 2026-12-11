/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Rational lines on a cubic surface, and the part of a curve with
at most two rational vector directions in its span. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def surfaceLines {k : Type} [Field k] (G : Poly k 4) : Set (Submodule k (Vec k 4)) :=
  {W | finrank k W = 2 ∧ ∀ x ∈ W, eval x G = 0}

def offSurfaceLines {k : Type} [Field k] (G : Poly k 4) : Set (Point k 4) :=
  {q | ∀ W ∈ surfaceLines G, q ∉ linearPoints W}

/-- Counts on a good surface section, in its frame coordinates. A K-point
lying only on non-descended geometric lines belongs to the complement. -/
def cubicSurfaceSectionEstimate (β : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ c : ℝ, 0 < c ∧
    ∀ G : Poly K 4, geoForm 3 G → dimAtMost (singularCone (geometric G)) 1 → effective G = 4 →
      CardBound (surfaceLines G) c ∧ ∀ T : ℝ, 2 ≤ T →
        CardBound (atHeight (hypersurface G ∩ offSurfaceLines G) T) (c*T^β)

/-- The exponent used on good surface sections in the cubic fourfold count. -/
def goodCubicSurfaceEstimate : Prop := cubicSurfaceSectionEstimate (16/9)

/-- The geometric line assertions used to count lines on cubic surface sections. -/
def goodSurfaceLinesGeometry : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ H : ℝ, 0 < H ∧
    ∀ F : Poly K 4, geoForm 3 F → dimAtMost (singularCone (geometric F)) 1 → effective F = 4 →
      ¬ruled (geometric F) ∧ CardBound (surfaceLines F) H

theorem linearPoints_subsingleton_of_small_rank {k : Type} [Field k] {n : ℕ}
    (U : Submodule k (Vec k n)) (rank : finrank k U ≤ 1) : (linearPoints U).Subsingleton := by
  intro p hp q hq
  by_contra ne
  have hi := Projectivization.linearIndependent_pair_iff_ne.mpr ne
  let v : Fin 2 → Vec k n := ![p.rep,q.rep]
  have sub : Submodule.span k (Set.range v) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hp
    · exact hq
  have dim := Submodule.finrank_mono sub
  rw [finrank_span_eq_card (show LinearIndependent k v from hi),Fintype.card_fin] at dim
  omega

/-- A subspace of vector rank at most two which is not a contained line
meets a surface of positive degree δ in at most δ rational projective points. -/
theorem surfaceLine_properIntersection {k : Type} [Field k] {δ : ℕ} (F : Poly k 4)
    (hom : F.IsHomogeneous δ) (degreePos : 0<δ)
    (U : Submodule k (Vec k 4)) (rank : finrank k U ≤ 2) (proper : U ∉ surfaceLines F) :
    CardBound (hypersurface F ∩ linearPoints U) (δ:ℝ) := by
  classical
  let S := hypersurface F ∩ linearPoints U
  by_cases low : finrank k U ≤ 1
  · have sub : S.Subsingleton := fun _ hp _ hq ↦ linearPoints_subsingleton_of_small_rank U low hp.2 hq.2
    have count := (Set.ncard_le_one sub.finite).mpr sub
    exact ⟨sub.finite, by exact_mod_cast count.trans degreePos⟩
  have r : finrank k U = 2 := by omega
  let b := finBasisOfFinrankEq k U r
  let G := linearPullback (frameEmbedding b) F
  by_cases zero : G = 0
  · have line : U ∈ surfaceLines F := by
      refine ⟨r, fun x hx ↦ ?_⟩
      let y := b.equivFun ⟨x,hx⟩
      have eq : frameEmbedding b y = x := by simp [frameEmbedding,y]
      exact eq ▸ ((eval_linearPullback (frameEmbedding b) y F).symm.trans (show eval y G = 0 by rw [zero,map_zero]))
    exact (proper line).elim
  · have degree := hypersurface_dimDegree (d := 0) (homogeneous_linearPullback (frameEmbedding b) hom) zero degreePos
    obtain ⟨finite, count⟩ := zeroDimensional_pointCount (Ideal.span {G}) degree
    rw [idealPoints_span_form] at finite count
    let proj (q : S) : hypersurface G := ⟨framePoint b ⟨q.val,q.property.2⟩,
      framePoint_mem_section b _ hom q.property.1⟩
    have inj : Function.Injective proj := fun x y h ↦ Subtype.ext (congrArg (fun p : linearPoints U ↦ p.val)
      (framePoint_injective b (congrArg Subtype.val h)))
    let _ := finite.fintype
    have fin : Finite S := Finite.of_injective proj inj
    have le := Nat.card_le_card_of_injective proj inj
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
    exact ⟨Set.toFinite S, by exact_mod_cast le.trans count⟩

theorem cubicSurface_smallSpan_proper {k : Type} [Field k] (F : Poly k 4) (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k 4)) (rank : finrank k U ≤ 2) (proper : U ∉ surfaceLines F) :
    CardBound (hypersurface F ∩ linearPoints U) 3 :=
  surfaceLine_properIntersection F hom (by decide) U rank proper

/-- In at most two independent rational vector directions, a cubic
has at most three projective points outside its rational lines. -/
theorem cubicSurface_smallSpan_offLines {k : Type} [Field k] (F : Poly k 4) (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k 4)) (rank : finrank k U ≤ 2) :
    CardBound ((hypersurface F ∩ offSurfaceLines F) ∩ linearPoints U) 3 := by
  by_cases line : U ∈ surfaceLines F
  · have empty : (hypersurface F ∩ offSurfaceLines F) ∩ linearPoints U = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ h.1.2 U line h.2)
    rw [empty]; exact ⟨Set.finite_empty, by norm_num⟩
  · exact (cubicSurface_smallSpan_proper F hom U rank line).subset (fun _ h ↦ ⟨h.1.1,h.2⟩)

theorem degreeOneCurve_offSurfaceLines {k : Type} [Field k] (F : Poly k 4) (hom : F.IsHomogeneous 3)
    (I : Ideal (Poly k 4)) (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 1) (inside : F ∈ I) :
    CardBound (idealPoints I ∩ offSurfaceLines F) 3 := by
  let U := Submodule.span k (Projectivization.rep '' idealPoints I)
  have bound := cubicSurface_smallSpan_offLines F hom U (curve_rationalSpan_rank I prime degree)
  exact bound.subset (fun q h ↦ ⟨⟨h.1 F inside,h.2⟩,Submodule.subset_span ⟨q,h.1,rfl⟩⟩)

end DimensionGrowth
