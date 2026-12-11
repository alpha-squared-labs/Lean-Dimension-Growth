/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCutoffSlices
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceChart
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineSurfaceDirections
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveBudget
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! For the coarse coefficient-height cutoff, a smooth boundary controls the lines containing two
original box points. Each degree-one component of the auxiliary cut has at most three points left.
This argument applies to both conical and nonconical slices.

For related affine conic estimates, see C. Liu, *Conics and rational points of bounded height on
cubic surfaces* (2026), arXiv:2601.10895v5, Propositions 8.1 and 8.7, Theorem 8.8 and Corollary
8.10. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- On a degree-one component, points outside the repeated lines cost at
most the surface degree. The rational span can have rank less than two. -/
theorem affineLinearComponent_singletons_of_degree {d : ℕ} (F : Poly K 4) (hom : F.IsHomogeneous d)
    (positive : 0<d) (B : ℝ)
    (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I) (deg : DimDegree I 1 1) (inside : F ∈ I) :
    CardBound {x ∈ integralBox K 3 B | x ∉ repeatedAffineLinePoints F B ∧ Fin.snoc x 1 ∈ zeroLocus K I} (d:ℝ) := by
  let U := Submodule.span K (Projectivization.rep '' idealPoints I)
  let S := {x ∈ integralBox K 3 B | x ∉ repeatedAffineLinePoints F B ∧ Fin.snoc x 1 ∈ zeroLocus K I}
  have span (x : Vec K 3) (h : Fin.snoc x 1 ∈ zeroLocus K I) : integralChartPoint x ∈ linearPoints U :=
    Submodule.subset_span ⟨_,integralChartPoint_ideal prime h,rfl⟩
  by_cases contained : U ∈ surfaceLines F
  · have single : S.Subsingleton := by
      intro x hx y hy
      by_contra ne
      exact hx.2.1 ⟨hx.1,U,contained,(integralChartPoint_subspace U x).mp (span x hx.2.2),
        y,hy.1,(integralChartPoint_subspace U y).mp (span y hy.2.2),ne⟩
    exact ⟨single.finite,by exact_mod_cast ((Set.ncard_le_one single.finite).mpr single).trans positive⟩
  · have bounds := surfaceLine_properIntersection F hom positive U (curve_rationalSpan_rank I prime deg) contained
    have maps : Set.MapsTo integralChartPoint S (hypersurface F ∩ linearPoints U) :=
      fun x hx ↦ ⟨integralChartPoint_ideal prime hx.2.2 F inside,span x hx.2.2⟩
    have inj := integralChartPoint_injective (K := K) (n := 3)
    exact ⟨Set.Finite.of_injOn maps inj.injOn bounds.1,
      (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj.injOn bounds.1)).trans bounds.2⟩

theorem affineLinearExceptions_of_degree {d : ℕ} (F : Poly K 4) (hom : F.IsHomogeneous d)
    (positive : 0<d) (B : ℝ)
    (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ)
    (prime : ∀ i, IsProjectiveIdeal (I i)) (degree : ∀ i, DimDegree (I i) 1 (δ i)) (contains : ∀ i, F ∈ I i) :
    CardBound {x ∈ integralBox K 3 B | x ∉ repeatedAffineLinePoints F B ∧
      ∃ i, δ i = 1 ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)} ((r:ℝ)*d) := by
  classical
  let S (i : Fin r) := {x ∈ integralBox K 3 B | x ∉ repeatedAffineLinePoints F B ∧ δ i = 1 ∧
    Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have per (i) : CardBound (S i) (d:ℝ) := by
    by_cases one : δ i = 1
    · exact (affineLinearComponent_singletons_of_degree F hom positive B (I i) (prime i) (one ▸ degree i) (contains i)).subset
        (fun _ hx ↦ ⟨hx.1,hx.2.1,hx.2.2.2⟩)
    · have empty : S i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hx ↦ one hx.2.2.1)
      rw [empty]; exact ⟨Set.finite_empty,by simp⟩
  have cover (x : Vec K 3) (hx : x ∈ integralBox K 3 B ∧ x ∉ repeatedAffineLinePoints F B ∧
      ∃ i, δ i = 1 ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)) : ∃ i, x ∈ S i := by
    obtain ⟨i,hi,mem⟩ := hx.2.2; exact ⟨i,hx.1,hx.2.1,hi,mem⟩
  simpa only [Fintype.card_fin] using cardBound_of_finite_cover _ S cover per

theorem affineLinearComponent_singletons (F : Poly K 4) (hom : F.IsHomogeneous 3) (B : ℝ)
    (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I) (deg : DimDegree I 1 1) (inside : F ∈ I) :
    CardBound {x ∈ integralBox K 3 B | x ∉ repeatedAffineLinePoints F B ∧ Fin.snoc x 1 ∈ zeroLocus K I} 3 :=
  affineLinearComponent_singletons_of_degree F hom (by decide) B I prime deg inside

theorem affineLinearExceptions (F : Poly K 4) (hom : F.IsHomogeneous 3) (B : ℝ)
    (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ)
    (prime : ∀ i, IsProjectiveIdeal (I i)) (degree : ∀ i, DimDegree (I i) 1 (δ i)) (contains : ∀ i, F ∈ I i) :
    CardBound {x ∈ integralBox K 3 B | x ∉ repeatedAffineLinePoints F B ∧
      ∃ i, δ i = 1 ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)} ((r:ℝ)*3) :=
  affineLinearExceptions_of_degree F hom (by decide) B r I δ prime degree contains

/-- Every smooth-top cubic with a proper covering cut of this degree has
the desired count, uniformly in its coefficients and any affine vertex. -/
theorem smoothAffine_count_of_cut_exponents (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (D τ η : ℝ) (hd : 0 < D) (hτ : 0 ≤ τ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      ∀ (m : ℕ) (H : Poly K 4),
      (m:ℝ) ≤ D*B^(1/2+τ:ℝ) → H.IsHomogeneous m → (¬ affineCubicClosure f 1 0 ∣ H) →
      (∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0) → CardBound (zeroBox f B) (C*B^(1+2*τ+η)) := by
  classical
  obtain ⟨C,hC,nonlinear⟩ := affineNonlinearCurveBudget_exponents curvesIn K (3*D) τ η (by positivity) hτ hη
  obtain ⟨M,hM,many⟩ := affineSurface_repeatedLines_of_curves curvesIn.projective K
  refine ⟨M+9*D+C,by positivity,?_⟩
  intro f B hB deg smooth m H bound hom proper van
  let F := affineCubicClosure f 1 0
  have geo := affineCubicClosure_geo deg smooth 1 one_ne_zero 0
  obtain ⟨r,I,δ,budget,prime,pos,degree,contains,parts⟩ := cubicSection_curveFamily geo hom proper
  let U := B^(1/2+τ:ℝ)
  let V := B^(1+2*τ+η)
  have unit : 1 ≤ B := by linarith
  have total : (∑ i, (δ i:ℝ)) ≤ (3*D)*U := calc
    _ ≤ (m:ℝ)*3 := by exact_mod_cast budget
    _ ≤ _ := (mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)
  have small : (r:ℝ)*3 ≤ 9*D*V := by
    have terms : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := calc
      _ = ∑ i : Fin r, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast pos i
    have le : U ≤ V := Real.rpow_le_rpow_of_exponent_le unit (by linarith)
    have count := terms.trans (total.trans (mul_le_mul_of_nonneg_left le (by positivity)))
    linarith
  have first := many f deg smooth B hB
  have lineSize : M*B ≤ M*V := by
    have BV : B ≤ V := (Real.rpow_one B).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le unit (by linarith : 1 ≤ 1+2*τ+η))
    exact mul_le_mul_of_nonneg_left BV hM.le
  have tiny := (affineLinearExceptions F geo.1 B r I δ prime degree contains).weaken small
  have all := ((first.weaken lineSize).union tiny).union (nonlinear B hB r I δ prime degree total)
  refine (all.subset ?_).weaken (by dsimp only [V]; ring_nf; rfl)
  intro x hx
  by_cases repeated : x ∈ repeatedAffineLinePoints F B
  · exact Or.inl (Or.inl repeated)
  have nz : Fin.snoc (α := fun _ ↦ K) x 1 ≠ 0 := fun h ↦ (one_ne_zero : (1:K) ≠ 0)
    (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun h (Fin.last 3))
  have fx : eval (Fin.snoc x 1) F = 0 := by
    simpa only [F,sub_zero,Fin.append_right_eq_snoc,one_pow,one_mul,hx.2] using
      affineCubicClosure_point f deg 1 0 x
  obtain ⟨i,hit⟩ := parts _ nz fx (van x hx)
  by_cases many : 2 ≤ δ i
  · exact Or.inr ⟨hx.1,i,many,hit⟩
  · exact Or.inl (Or.inr ⟨hx.1,repeated,i,by have := pos i; omega,hit⟩)

theorem smoothAffine_count_of_cut_and_curves (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (D η : ℝ) (hd : 0 < D) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      ∀ (m : ℕ) (H : Poly K 4),
      (m:ℝ) ≤ D*B^(1/2+η:ℝ) → H.IsHomogeneous m → (¬ affineCubicClosure f 1 0 ∣ H) →
      (∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0) → CardBound (zeroBox f B) (C*B^(1+3*η)) := by
  simpa only [show 1+2*η+η = 1+3*η by ring] using
    smoothAffine_count_of_cut_exponents curvesIn K D η η hd hη.le hη

theorem smoothAffine_count_of_properCut (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (D η : ℝ) (hd : 0 < D) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      ∀ (m : ℕ) (H : Poly K 4),
      (m:ℝ) ≤ D*B^(1/2+η:ℝ) → H.IsHomogeneous m → (¬ affineCubicClosure f 1 0 ∣ H) →
      (∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0) → CardBound (zeroBox f B) (C*B^(1+3*η)) :=
  smoothAffine_count_of_cut_and_curves (curveCountingInput_of_published pub) K D η hd hη

/-- The earlier bounded-line formulation of the proper-cut count. -/
theorem affineCubic_count_of_properCut (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (A D η : ℝ) (_ha : 0 < A) (hd : 0 < D) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      CardBound (surfaceLines (affineCubicClosure f 1 0)) A → ∀ (m : ℕ) (H : Poly K 4),
      (m:ℝ) ≤ D*B^(1/2+η:ℝ) → H.IsHomogeneous m → (¬ affineCubicClosure f 1 0 ∣ H) →
      (∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0) → CardBound (zeroBox f B) (C*B^(1+3*η)) := by
  obtain ⟨C,hC,count⟩ := smoothAffine_count_of_properCut pub K D η hd hη
  exact ⟨C,hC,fun f B hB deg smooth _ ↦ count f B hB deg smooth⟩

/-- The uniform affine estimate required by the ternary-frame reduction. -/
theorem smoothAffine_highCoefficients_of_curves (aux : Claim.surfaceAndConicCovers) (curvesIn : CurveCountingInput)
    (K : Type) [Field K] [NumberField K] (ν c ε : ℝ) (threshold : 6-3*Real.sqrt 3 < ν) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) → CardBound (zeroBox f B) (C*B^(1+ε)) := by
  let η := ε/3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D,hD,cut⟩ := coarseAffine_originalCut aux K ν c η threshold hc hη
  obtain ⟨C,hC,count⟩ := smoothAffine_count_of_cut_and_curves curvesIn K D η hD hη
  refine ⟨C,hC,?_⟩
  intro f B hB deg smooth high
  obtain ⟨m,H,bound,hom,proper,points⟩ := cut f B hB deg smooth high
  simpa only [show 3*η = ε by dsimp [η]; ring] using count f B hB deg smooth m H bound hom proper points

theorem smoothAffine_highCoefficients (aux : Claim.surfaceAndConicCovers) (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (ν c ε : ℝ) (threshold : 6-3*Real.sqrt 3 < ν) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) → CardBound (zeroBox f B) (C*B^(1+ε)) :=
  smoothAffine_highCoefficients_of_curves aux (curveCountingInput_of_published pub) K ν c ε threshold hc hε

theorem coarseAffine_count (_ruledCase : Claim.affineRuledCubic) (aux : Claim.surfaceAndConicCovers)
    (pub : Claim.publishedCounting) (_geometry : Claim.ruledSurfaceGeometry)
    (K : Type) [Field K] [NumberField K] (ν c ε : ℝ) (threshold : 6-3*Real.sqrt 3 < ν) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) → CardBound (zeroBox f B) (C*B^(1+ε)) :=
  smoothAffine_highCoefficients aux pub K ν c ε threshold hc hε

/-- The whole cutoff follows from the two published counting inputs,
without the affine ruled lemma or a classification of the smooth-top slices. -/
theorem coarseCoefficientCutoff_of_published (ps : Claim.publishedCover) (bck : Claim.publishedCounting) :
    Claim.coarseCoefficientCutoff :=
  coarseCutoff_of_affineSlices retainedTernaryRestriction (smoothAffine_highCoefficients (surfaceAndConicCovers_of_published ps) bck)

theorem coarseCoefficientCutoff_from_slices : Inference.coarseCoefficientCutoff := by
  intro _ _ aux pub _ _ _ restriction _
  exact coarseCutoff_of_affineSlices restriction (smoothAffine_highCoefficients aux pub)

end DimensionGrowth
