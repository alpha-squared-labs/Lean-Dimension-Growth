/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionGoodPoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The bad short-section count. A codimension-two Grassmannian family costs two
powers of the first row width. They exactly cancel the first-minimum
denominator in the quadratic surface point bound in the same frame. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The geometric chart cover needed for a specified family of
K-subspaces. Every original pivot chart containing a member is covered. -/
def sectionChartCover {K : Type} [Field K] {m s : ℕ} (b : ℕ)
    (S : Set (Submodule K (Vec K (m+1)))) : Prop :=
  ∀ e : Fin 4 ⊕ Fin s ≃ Fin (m+1), ∃ Z : Set (Vec (Alg K) (4*s)),
    complexity Z b ∧ dimAtMost Z ((4*s-2:ℕ):ℤ) ∧
    ∀ (U : Submodule K (Vec K (m+1))), U ∈ S → ∀ W,
      (baseSpace U : Set _) = chartSection e W → W ∈ Z

/-- The bound on original points on a single geometrically integral
section from the cubic surface count and coordinate heights in a minimum frame. -/
theorem properSection_quadraticPointBound (surfaces : Claim.cubicSurfaces)
    (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)), F.IsHomogeneous 3 → ∀ (B R : ℝ), 0 < B →
      ∀ U ∈ properSectionsAtMost F R, CardBound (atHeight (hypersurface F ∩ linearPoints U) B)
        (C*(B/relMinimum U 1)^2) := by
  obtain ⟨a,ha,surf⟩ := cubicEstimate_of_variety (d := 2) (surfaces K 3)
  obtain ⟨c,hc,basis⟩ := minimumFrame_sectionTransfer K (m+1) 4 (by decide)
  refine ⟨a*(2*c)^2,by positivity,?_⟩
  intro F hom B R pb U mem
  obtain ⟨b,_,transfer⟩ := basis U mem.1
  have pm := zero_lt_one.trans_le (relMinimum_one_le U (by decide : 1 ≤ 1) (by have := mem.1; omega))
  let P := linearPullback (frameEmbedding b) F
  let T := c*B/relMinimum U 1
  have pt : 0 < T := div_pos (mul_pos hc pb) pm
  have geo : geoForm 3 P := properSection_geoForm_in_basis F mem.1 mem.2.2 b
  have localPts : CardBound (atHeight (hypersurface P) T) (a*(2*T)^2) := by
    by_cases unit : 1 ≤ T
    · have bound := surf P geo (2*T) (by linarith) trivial
      apply (bound.subset (show atHeight (hypersurface P) T ⊆ atHeight (hypersurface P) (2*T) from
        fun _ h ↦ ⟨h.1,h.2.trans (by linarith)⟩)).weaken
      norm_num
    · have empty : atHeight (hypersurface P) T = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x h ↦ unit (x.one_le_mulHeight.trans h.2)
      rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  have pass := transfer F 3 hom Set.univ B (a*(2*T)^2) (by simpa only [Set.inter_univ] using localPts)
  apply CardBound.weaken (a := a*(2*T)^2)
  · exact pass.subset (fun x h ↦ ⟨⟨h.1.1,h.1.2,Set.mem_univ _⟩,h.2⟩)
  · dsimp only [T]; ring_nf; rfl

/-- The sum over an arbitrary proper family in codimension two, before
substituting the flag cutoff. No coefficient-height hypothesis is used. -/
theorem codimensionTwoSectionPoints (surfaces : Claim.cubicSurfaces)
    (K : Type) [Field K] [NumberField K] (m s b : ℕ) (dim : 4+s=m+1) (hs : 0 < s)
    {η : ℝ} (hη : 0 < η) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      F.IsHomogeneous 3 → 2 ≤ B → 1 ≤ R → ∀ S : Set (Submodule K (Vec K (m+1))),
      S ⊆ properSectionsAtMost F R → sectionChartCover (s := s) b S →
      CardBound (atHeight {x ∈ hypersurface F | ∃ U ∈ S, x ∈ linearPoints U} B) (C*R^((m:ℝ)+η)*B^2) := by
  classical
  obtain ⟨c,hc,points⟩ := properSection_quadraticPointBound surfaces K m
  obtain ⟨g,hg,frames⟩ := grassmannChart_count K b 3 s m dim
  obtain ⟨M,hM,cover⟩ := shortSubspace_minimumWidthCover K (m+1) 4 (by decide) η hη
  let a := 16*g*c*M^m
  have pa : 0 < a := by dsimp only [a]; positivity
  refine ⟨M*a,by positivity,?_⟩
  intro F B R hom hB hR S proper charts
  have pb : 0 < B := by linarith
  have pr := zero_lt_one.trans_le hR
  obtain ⟨t,L,levels,widths,bins⟩ := cover R hR
  choose Z compl codim inc using charts
  let part (j : Fin t) := {U ∈ S | ∀ i, L j i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L j i}
  let X (j : Fin t) := atHeight {x ∈ hypersurface F | ∃ U ∈ part j, x ∈ linearPoints U} B
  have per (j : Fin t) : CardBound (X j) (a*R^m*B^2) := by
    let J := L j 0
    let P := ∏ i, L j i
    have pj := zero_lt_one.trans_le ((widths j).1 0)
    have pJ : 0 < J := pj
    have pP : 0 ≤ P := Finset.prod_nonneg (fun i _ ↦ zero_le_one.trans ((widths j).1 i))
    have indices := frames (part j) Z 2 (L j) (by omega) ((widths j).1 0) (widths j).2.1
      (fun e ↦ ⟨compl e,codim e⟩)
      (fun U h ↦ frame_of_minimumWidths U (proper h.1).1 (L j) (fun i ↦ (h.2 i).2))
      (fun z _ mem e hp ↦ inc e _ mem.1 _ (baseSpace_eq_chartSection e z hp))
    have count : CardBound (part j) (g*P^m*J^2) := indices.weaken (by dsimp only [J,P]; field_simp; ring_nf; rfl)
    let pts (U : part j) := atHeight (hypersurface F ∩ linearPoints U.val) B
    have each (U : part j) : CardBound (pts U) (c*(4*B/J)^2) := by
      have member := proper U.property.1
      have pm := zero_lt_one.trans_le (relMinimum_one_le U.val (by decide : 1 ≤ 1) (by have := member.1; omega))
      have first : J ≤ 4*relMinimum U.val 1 := (U.property.2 0).1
      have le : B/relMinimum U.val 1 ≤ 4*B/J := (div_le_div_iff₀ pm pj).mpr
        ((mul_le_mul_of_nonneg_left first pb.le).trans_eq (by ring))
      apply (points F hom B R pb U.val member).weaken
      gcongr
    apply (cardBound_of_set_cover count (X j) pts ?_ (by positivity) each).weaken
    · calc
        _ = 16*g*c*(P^m)*B^2 := by field_simp [pJ.ne']; ring
        _ ≤ 16*g*c*((M*R)^m)*B^2 := by gcongr; exact (widths j).2.2
        _ = _ := by dsimp only [a]; rw [mul_pow]; ring
    · rintro x ⟨⟨hx,U,mem,onU⟩,height⟩
      exact ⟨⟨U,mem⟩,⟨hx,onU⟩,height⟩
  apply (cardBound_of_finite_cover _ X ?_ per).weaken
  · rw [Fintype.card_fin]
    calc
      _ ≤ (M*R^η)*(a*R^m*B^2) := mul_le_mul_of_nonneg_right levels (by positivity)
      _ = _ := by rw [Real.rpow_add pr (m:ℝ),Real.rpow_natCast]; ring
  · rintro x ⟨⟨onF,U,mem,onU⟩,height⟩
    obtain ⟨j,range⟩ := bins U (proper mem).1 (proper mem).2.1
    exact ⟨j,⟨onF,U,⟨mem,range⟩,onU⟩,height⟩

/-- Use the good-section count and a codimension-two cover only of the
bad *integral* sections to obtain precisely the proper-section half
of SEC, at the same cutoff, in the original projective embedding. -/
theorem shortIntegralSection_count_of_curves (curveBounds : ProjectiveCurvePointBounds) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (surfaces : Claim.cubicSurfaces)
    (lineEstimate : Claim.lineCount) (surfaceGeometry : Claim.ruledSurfaceGeometry) (K : Type) [Field K] [NumberField K]
    (m s b : ℕ) (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9) (dim : 4+s=m+1) {A ε : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → 1 ≤ R → R ≤ A*B^((m+1-4:ℝ)/m) →
      sectionChartCover (s := s) b {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)} →
      CardBound {x ∈ atHeight (hypersurface F) B | shortIntegralSection F x.rep R} (C*B^((m+1-2:ℝ)+ε)) := by
  obtain ⟨c,hc,good⟩ := goodShortSections_of_curves curveBounds aux conics lineEstimate surfaceGeometry K m dims hA hε
  obtain ⟨v,hv,bad⟩ := codimensionTwoSectionPoints surfaces K m s b dim (by omega) hε
  refine ⟨c+v*A^((m:ℝ)+ε),by positivity,?_⟩
  intro F B R hf hB hR cap charts
  have unit : 1 ≤ B := by linarith
  let q := (m+1-4:ℝ)/m
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : q ≤ 1 := (div_le_iff₀ pm).mpr (by linarith)
  have exp : q*m+2 = m+1-2 := by dsimp only [q]; field_simp; ring
  have power := shortSection_cutoff_power unit (zero_le_one.trans hR) hA cap hq pm.le hε.le exp.le
  rw [Real.rpow_two] at power
  have family := bad F B R hf.1 hB hR {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)}
    (fun _ h ↦ h.1) charts
  have total := (good F B R hf hB hR cap).union family
  apply (total.subset ?_).weaken
  · rw [add_mul]
    exact add_le_add le_rfl (by rw [mul_assoc v] ; exact (mul_le_mul_of_nonneg_left power hv.le).trans_eq (mul_assoc ..).symm)
  · rintro x ⟨⟨hx,height⟩,U,onU,h,dimU,z,span,geo⟩
    by_cases badU : badSurfaceSection (geometric F) (baseSpace U)
    · exact Or.inr ⟨⟨hx,U,⟨⟨dimU,h,z,span,geo⟩,badU⟩,onU⟩,height⟩
    · exact Or.inl ⟨⟨hx,U,dimU,h,badU,onU⟩,height⟩

theorem shortIntegralSection_count_of_charts (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (surfaces : Claim.cubicSurfaces)
    (lineEstimate : Claim.lineCount) (surfaceGeometry : Claim.ruledSurfaceGeometry) (K : Type) [Field K] [NumberField K]
    (m s b : ℕ) (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9) (dim : 4+s=m+1) {A ε : ℝ}
    (hA : 1 ≤ A) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → 1 ≤ R → R ≤ A*B^((m+1-4:ℝ)/m) →
      sectionChartCover (s := s) b {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)} →
      CardBound {x ∈ atHeight (hypersurface F) B | shortIntegralSection F x.rep R} (C*B^((m+1-2:ℝ)+ε)) :=
  shortIntegralSection_count_of_curves (projectiveCurvePointBounds_of_published pub) aux conics surfaces lineEstimate surfaceGeometry K m s b dims dim hA hε

end DimensionGrowth
