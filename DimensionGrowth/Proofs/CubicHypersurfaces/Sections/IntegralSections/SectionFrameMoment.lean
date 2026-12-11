/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Statements.Lattices
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames

/-! The frame average in the negative moment of the short-section counts for cubic fivefolds and
sixfolds. Each subspace is counted with its own maximum coefficient height and its actual number
of different short integral frames in the given minimum intervals. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

def sectionFrameBox (K : Type) [Field K] [NumberField K] (n : ℕ) (L : Fin 4 → ℝ) :=
  {z : Fin 4 → Vec K n | ∀ i, z i ∈ integralBox K n (L i)}

theorem sectionFrameBox_finite (K : Type) [Field K] [NumberField K] (n : ℕ) (L : Fin 4 → ℝ) :
    (sectionFrameBox K n L).Finite := by
  have scalar (i : Fin 4) := (integralWidth_card K (max 1 (L i)) (le_max_left ..)).1
  have entries (i : Fin 4) := Set.Finite.pi (fun _ : Fin n ↦ scalar i)
  apply (Set.Finite.pi entries).subset
  intro z hz i _ j _
  exact ⟨(hz i).1 j, fun v ↦ ((hz i).2 j v).trans (le_max_right ..)⟩

private theorem sectionHeights_finite {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (U : Submodule K (Vec K n)) (A : ℝ) :
    {h | ∃ z : Fin 4 → Vec K n, sectionMinFrame U z A ∧ h = coeffHeight (restricted F z)}.Finite := by
  let box := sectionFrameBox_finite K n (fun i ↦ A * relMinimum U (i.val+1))
  exact (box.image (fun z ↦ coeffHeight (restricted F z))).subset
    (fun _ ⟨z, frame, eq⟩ ↦ ⟨z, frame.2.2, eq.symm⟩)

theorem sectionHeight_le_fibreHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) {U : Submodule K (Vec K n)} {A : ℝ} {z : Fin 4 → Vec K n}
    (frame : sectionMinFrame U z A) :
    coeffHeight (restricted F z) ≤ fibreHeight F U A :=
  le_csSup (sectionHeights_finite F U A).bddAbove ⟨z,frame,rfl⟩

/-- The supremum used by the statement of NEG is attained by an
independent frame with each of the four prescribed width bounds. -/
theorem sectionHeight_attained {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (U : Submodule K (Vec K n)) (rank : finrank K U = 4) {A : ℝ} (large : 2 ≤ A) :
    ∃ z : Fin 4 → Vec K n, sectionMinFrame U z A ∧ fibreHeight F U A = coeffHeight (restricted F z) := by
  classical
  obtain ⟨z,ind,span,box⟩ := frame_of_minimumWidths U rank (fun i ↦ A*relMinimum U (i.val+1))
    (fun i ↦ mul_le_mul_of_nonneg_right large
      (zero_le_one.trans (relMinimum_one_le U (by omega) (by omega))))
  let S := {h | ∃ u : Fin 4 → Vec K n, sectionMinFrame U u A ∧ h = coeffHeight (restricted F u)}
  have fin := sectionHeights_finite F U A
  have entry : coeffHeight (restricted F z) ∈ S := ⟨z, ⟨ind,span,box⟩, rfl⟩
  obtain ⟨h,mem,top⟩ := fin.toFinset.exists_max_image id ⟨_,fin.mem_toFinset.mpr entry⟩
  have inside := fin.mem_toFinset.mp mem
  obtain ⟨u,hu,eq⟩ := inside
  refine ⟨u,hu,le_antisymm ?_ (sectionHeight_le_fibreHeight F hu)⟩
  exact (csSup_le ⟨_,entry⟩ (fun t ht ↦ top t (fin.mem_toFinset.mpr ht))).trans_eq eq

/-- The basis of a full-rank frame induces exactly its column substitution
on the section equation. -/
theorem sectionBasis_of_columns {K : Type} [Field K] {n r : ℕ} (F : Poly K n)
    {U : Submodule K (Vec K n)} {z : Fin r → Vec K n}
    (ind : LinearIndependent K z) (span : Submodule.span K (Set.range z) = U) :
    ∃ b : Basis (Fin r) K U, (∀ i, (b i : Vec K n) = z i) ∧
      linearPullback (frameEmbedding b) F = restricted F z := by
  subst U
  let b := Basis.span ind
  have matrix : (frameEmbedding b).toMatrix' = (Matrix.of z).transpose := by
    ext i j
    change frameEmbedding b (Pi.single j 1) i = z j i
    simp [frameEmbedding, b, Pi.single_apply]
  refine ⟨b, by simp [b], ?_⟩
  simp only [linearPullback, matrix, MvPolynomial.aeval_def, restricted]
  rfl

/-- A frame attaining the equation height also transfers the count of
every subset of that same surface to the original projective space. -/
theorem maximalSectionFrame_transfer (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A : ℝ) (large : 2 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (U : Submodule K (Vec K n)), finrank K U = 4 →
      ∃ b : Basis (Fin 4) K U,
        coeffHeight (linearPullback (frameEmbedding b) F) = fibreHeight F U A ∧
        ∀ δ : ℕ, F.IsHomogeneous δ → ∀ (T : Set (Point K 4)) (B H : ℝ),
          CardBound (atHeight (hypersurface (linearPullback (frameEmbedding b) F) ∩ T)
            (C*B/relMinimum U 1)) H →
          CardBound (atHeight {q ∈ hypersurface F | ∃ h : q ∈ linearPoints U,
            framePoint b ⟨q,h⟩ ∈ T} B) H := by
  obtain ⟨C, pos, height⟩ := shortBasis_coordinateHeight K n 4 (by decide) A (by linarith)
  refine ⟨C, pos, ?_⟩
  intro F U rank
  obtain ⟨z, ⟨ind, span, box⟩, top⟩ := sectionHeight_attained F U rank large
  obtain ⟨b, cols, eq⟩ := sectionBasis_of_columns F ind span
  have hj := zero_lt_one.trans_le (relMinimum_one_le U (by decide : 1 ≤ 1) (by omega))
  exact ⟨b, eq ▸ top.symm, fun _ hom ↦ frameSection_count_of_height b pos hj
    (height U rank b (fun i ↦ (cols i) ▸ box i)) F hom⟩

/-- Heights of the bounded first-column shears of a specified starting frame. -/
def sectionShearHeights {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n)
    (U : Submodule K (Vec K n)) (z : Fin 4 → Vec K n) (A : ℝ) : Set ℝ :=
  {h | ∃ w, integralFirstColumnShear z w ∧ sectionMinFrame U w A ∧ h = coeffHeight (restricted F w)}

private theorem shearHeights_finite {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (U : Submodule K (Vec K n)) (z : Fin 4 → Vec K n) (A : ℝ) :
    (sectionShearHeights F U z A).Finite := (sectionHeights_finite F U A).subset
      (fun _ ⟨w, _, hw, eq⟩ ↦ ⟨w, hw, eq⟩)

theorem sectionShearHeight_attained {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) {U : Submodule K (Vec K n)} {z : Fin 4 → Vec K n} (start : sectionMinFrame U z 2)
    {A : ℝ} (hA : 2 ≤ A) : ∃ w, integralFirstColumnShear z w ∧ sectionMinFrame U w A ∧
      sSup (sectionShearHeights F U z A) = coeffHeight (restricted F w) := by
  classical
  let T := sectionShearHeights F U z A
  have finite := shearHeights_finite F U z A
  have rank : finrank K U = 4 := by rw [← start.2.1, finrank_span_eq_card start.1, Fintype.card_fin]
  have self : integralFirstColumnShear z z := by
    refine ⟨0, fun _ ↦ isIntegral_zero, ?_⟩
    funext i; cases i using Fin.cases <;> simp
  have enlargement : sectionMinFrame U z A := ⟨start.1, start.2.1, fun i ↦
    ⟨(start.2.2 i).1, fun j v ↦ ((start.2.2 i).2 j v).trans (mul_le_mul_of_nonneg_right hA
      (zero_le_one.trans (relMinimum_one_le U (by omega) (by omega))))⟩⟩
  have mem : coeffHeight (restricted F z) ∈ T := ⟨z,self,enlargement,rfl⟩
  obtain ⟨h,hh,top⟩ := finite.toFinset.exists_max_image id ⟨_,finite.mem_toFinset.mpr mem⟩
  obtain ⟨w, shear, hw, eq⟩ := finite.mem_toFinset.mp hh
  refine ⟨w,shear,hw,le_antisymm ?_ (le_csSup finite.bddAbove (eq ▸ finite.mem_toFinset.mp hh))⟩
  exact (csSup_le ⟨_,mem⟩ (fun t ht ↦ top t (finite.mem_toFinset.mpr ht))).trans_eq eq

/-- A section height may use any family containing the bounded integral
shears of one minimum frame chosen for each subspace. -/
def dominatesSectionShears {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (A : ℝ) (h : Submodule K (Vec K n) → ℝ) : Prop :=
  ∀ U : Submodule K (Vec K n), finrank K U = 4 → 0 < h U ∧ ∃ z : Fin 4 → Vec K n, sectionMinFrame U z 2 ∧
    ∀ w, integralFirstColumnShear z w → sectionMinFrame U w A → coeffHeight (restricted F w) ≤ h U

theorem fibreHeight_dominatesShears {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) {A : ℝ} (ha : 2 ≤ A) :
    dominatesSectionShears F A (fun U ↦ fibreHeight F U A) := by
  intro U rank
  obtain ⟨w, _, top⟩ := sectionHeight_attained F U rank ha
  obtain ⟨z, iz, sz, box⟩ := frame_of_minimumWidths U rank (fun i : Fin 4 ↦ 2*relMinimum U (i.val+1))
    (fun _ ↦ le_rfl)
  refine ⟨?_, z, ⟨iz,sz,box⟩, fun _ _ frame ↦ sectionHeight_le_fibreHeight F frame⟩
  change 0 < fibreHeight F U A
  rw [top]
  exact Height.mulHeight_pos _

theorem sectionShearHeight_dominatesShears {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) {A : ℝ} (ha : 2 ≤ A) (seed : Submodule K (Vec K n) → Fin 4 → Vec K n)
    (start : ∀ U : Submodule K (Vec K n), finrank K U = 4 → sectionMinFrame U (seed U) 2) :
    dominatesSectionShears F A (fun U ↦ sSup (sectionShearHeights F U (seed U) A)) := by
  intro U rank
  obtain ⟨w, _, _, top⟩ := sectionShearHeight_attained F (start U rank) ha
  refine ⟨?_, seed U, start U rank, fun w shear frame ↦ ?_⟩
  · change 0 < sSup (sectionShearHeights F U (seed U) A)
    rw [top]
    exact Height.mulHeight_pos _
  · exact le_csSup (shearHeights_finite F U (seed U) A).bddAbove ⟨w,shear,frame,rfl⟩

/-- Divide the full matrix sum by the multiplicity of actual shears. -/
theorem sectionShear_negativeMoment_transfer (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1 : ℝ), ∀ (n : ℕ) (F : Poly K n) (L : Fin 4 → ℝ) (S : Finset (Submodule K (Vec K n)))
      (α : ℝ), 0 ≤ α → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      (∀ U ∈ S, finrank K U = 4 ∧ ∀ i, L i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L i) →
      ∀ h, dominatesSectionShears F (4*A) h →
      (∑ U ∈ S, (h U)^(-α)) * ((∏ i, L i)/L 0^4) ≤
        ∑ᶠ z ∈ sectionFrameBox K n (fun i ↦ A*L i), coeffHeight (restricted F z)^(-α) := by
  classical
  obtain ⟨A,hA,shears⟩ := integralShearMultiplicity K
  refine ⟨A,hA,?_⟩
  intro n F L S α hα hL order members h dominates
  let P := ∏ i, L i
  let weight (z : Fin 4 → Vec K n) := coeffHeight (restricted F z)^(-α)
  let H (U : Submodule K (Vec K n)) := (h U)^(-α)
  have frameSets (U : S) : ∃ T : Finset (Fin 4 → Vec K n), P/L 0^4 ≤ T.card ∧
      ∀ z ∈ T, Submodule.span K (Set.range z) = U.val ∧ z ∈ sectionFrameBox K n (fun i ↦ A*L i) ∧
        coeffHeight (restricted F z) ≤ h U.val := by
    obtain ⟨rank, widths⟩ := members U.val U.property
    obtain ⟨z,⟨ind,span,box⟩,maximal⟩ := (dominates U.val rank).2
    obtain ⟨T,size,good⟩ := shears 3 n z L hL order ind (fun i ↦
      ⟨(box i).1, fun j v ↦ ((box i).2 j v).trans (widths i).2⟩)
    refine ⟨T,size,fun w hw ↦ ?_⟩
    obtain ⟨shear,wi,ws,wb⟩ := good w hw
    refine ⟨ws.trans span, wb, maximal w shear ⟨wi,ws.trans span,fun i ↦ ⟨(wb i).1,fun j v ↦ ((wb i).2 j v).trans ?_⟩⟩⟩
    exact (mul_le_mul_of_nonneg_left (widths i).1 (zero_le_one.trans hA)).trans_eq (by ring)
  choose T size good using frameSets
  have disjoint : (↑(Finset.univ : Finset S) : Set S).PairwiseDisjoint T := by
    intro U _ V _ ne
    apply Finset.disjoint_left.mpr
    intro z hz hv
    exact ne (Subtype.ext ((good U z hz).1.symm.trans (good V z hv).1))
  let box := sectionFrameBox_finite K n (fun i ↦ A*L i)
  rw [finsum_mem_eq_finite_toFinset_sum _ box]
  calc
    _ = ∑ U : S, H U.val * (P/L 0^4) := by
      rw [← Finset.sum_mul,Finset.sum_coe_sort]
    _ ≤ ∑ U : S, ∑ z ∈ T U, weight z := by
      apply Finset.sum_le_sum
      intro U _
      have nonneg : 0 ≤ H U.val := Real.rpow_nonneg (dominates U.val (members _ U.property).1).1.le _
      calc
        _ ≤ H U.val * (T U).card := mul_le_mul_of_nonneg_left (size U) nonneg
        _ = ∑ _z ∈ T U, H U.val := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun z hz ↦ Real.rpow_le_rpow_of_nonpos
          (Height.mulHeight_pos _) (good U z hz).2.2 (neg_nonpos.mpr hα))
    _ = ∑ z ∈ Finset.univ.biUnion T, weight z := (Finset.sum_biUnion disjoint).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
      obtain ⟨U,_,hz⟩ := Finset.mem_biUnion.mp hz
      exact box.mem_toFinset.mpr (good U z hz).2.1)
      (fun z _ _ ↦ Real.rpow_nonneg (Height.mulHeight_pos _).le _)

/-- The transfer for the maximum over all bounded frames. -/
theorem sectionFrame_negativeMoment_transfer (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1 : ℝ), ∀ (n : ℕ) (F : Poly K n) (L : Fin 4 → ℝ) (S : Finset (Submodule K (Vec K n)))
      (α : ℝ), 0 ≤ α → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      (∀ U ∈ S, finrank K U = 4 ∧ ∀ i, L i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L i) →
      (∑ U ∈ S, fibreHeight F U (4*A)^(-α)) * ((∏ i, L i)/L 0^4) ≤
        ∑ᶠ z ∈ sectionFrameBox K n (fun i ↦ A*L i), coeffHeight (restricted F z)^(-α) := by
  obtain ⟨A,hA,transfer⟩ := sectionShear_negativeMoment_transfer K
  exact ⟨A,hA,fun n F L S α hα hL order members ↦
    transfer n F L S α hα hL order members _ (fibreHeight_dominatesShears F (by linarith))⟩

end DimensionGrowth
