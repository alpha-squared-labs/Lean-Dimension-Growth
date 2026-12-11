/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the TauCeti LICENSE.
Adapted from TauCeti commit 76161b5bdcd3de41c082299e49a89d93c588fb3f,
NumberTheory/GeometryOfNumbers/LatticePointCount and MeasureTheory/Group/Measure.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.NumberTheory.GeometryOfNumbers.BoundaryCount
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Frontier
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import Mathlib.MeasureTheory.Group.Measure

/-! The unshifted lattice count used for ordinary ideal classes. Only the cells
meeting the frontier enter the error. The boundary bound is TauCeti's Lipschitz
parametrization estimate. -/

public noncomputable section
open Bornology MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise Topology

namespace DimensionGrowth

private theorem measure_union_cells {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (mu : Measure E) [mu.IsAddRightInvariant]
    {G F : Set E} (hFm : MeasurableSet F)
    (hdisj : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F})
    {T : Finset E} (hT : ↑T ⊆ G) :
    mu (⋃ w ∈ T, {y : E | y - w ∈ F}) = T.card * mu F := by
  rw [measure_biUnion_finset (fun w₁ h₁ w₂ h₂ h ↦ hdisj w₁ (hT h₁) w₂ (hT h₂) h)
    fun w _ ↦ by
      have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
      rw [h]
      exact measurableSet_preimage (measurable_id.add_const (-w)) hFm]
  have htranslate (w : E) : mu {y : E | y - w ∈ F} = mu F := by
    have h : {y : E | y - w ∈ F} = (fun y : E ↦ y + -w) ⁻¹' F := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
    rw [h, measure_preimage_add_right]
  simp_rw [htranslate]
  simp

section Counting

/-- Lattice points whose fundamental cell meets the body. -/
private def cellsMeeting {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (F X : Set E) :
    Set E :=
  {w | w ∈ (L : Set E) ∧ ({y : E | y - w ∈ F} ∩ X).Nonempty}

/-- Lattice points whose entire fundamental cell lies in the body. -/
private def cellsInside {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (F X : Set E) :
    Set E :=
  {w | w ∈ (L : Set E) ∧ {y : E | y - w ∈ F} ⊆ X}

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L]
  {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] {F X : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lattice points whose cell meets a bounded set `X` are finitely many. -/
private theorem finite_cellsMeeting (hFb : IsBounded F) (hXb : IsBounded X) :
    (cellsMeeting L F X).Finite := by
  have hBsub : cellsMeeting L F X ⊆ (X + -F) ∩ (L : Set E) := by
    rintro w ⟨hwL, y, hyF, hyX⟩
    exact ⟨⟨y, hyX, -(y - w), by simpa using hyF, by simp⟩, hwL⟩
  exact (L.toAddSubgroup.finite_inter (isBounded_add hXb hFb.neg)).subset hBsub

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A cell meeting `X` and its complement meets `frontier X`, so it is counted by the thickened
frontier. -/
private theorem cellsMeeting_sdiff_subset (hFpc : IsPreconnected F) :
    cellsMeeting L F X \ cellsInside L F X ⊆ (frontier X + -F) ∩ (L : Set E) := by
  rintro w ⟨⟨hwL, hmeet⟩, hnA⟩
  obtain ⟨z, hzc, hzX⟩ := Set.not_subset.mp fun h ↦ hnA ⟨hwL, h⟩
  obtain ⟨y, hyc, hyfr⟩ :=
    ((Homeomorph.subRight w).isPreconnected_preimage.mpr hFpc).inter_frontier_nonempty
      hmeet ⟨z, hzc, hzX⟩
  exact ⟨⟨y, hyfr, -(y - w), by simpa using hyc, by simp⟩, hwL⟩

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A point lies in its own cell when the cell contains `0`. -/
private theorem mem_cell_self (hF₀ : (0 : E) ∈ F) (w : E) : w ∈ {y : E | y - w ∈ F} := by
  simpa using hF₀

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A cell inside `X` meets `X`. -/
private theorem cellsInside_subset_cellsMeeting (hF₀ : (0 : E) ∈ F) :
    cellsInside L F X ⊆ cellsMeeting L F X :=
  fun w hw ↦ ⟨hw.1, ⟨w, mem_cell_self hF₀ w, hw.2 (mem_cell_self hF₀ w)⟩⟩

/-- The cells inside `X` have total volume at most that of `X`, which is at most the total volume
of the cells meeting `X`. -/
private theorem ncard_cells_mul_measureReal_bounds
    (hF₀ : (0 : E) ∈ F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F) (hXb : IsBounded X) :
    ((cellsInside L F X).ncard : ℝ) * μ.real F ≤ μ.real X ∧
      μ.real X ≤ ((cellsMeeting L F X).ncard : ℝ) * μ.real F := by
  classical
  have hdisj : ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F} := fun w₁ h₁ w₂ h₂ hne ↦
    Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (hFu y w₁ h₁ w₂ h₂ hy₁ hy₂)
  have hBfin : (cellsMeeting L F X).Finite := finite_cellsMeeting hFb hXb
  have hAfin : (cellsInside L F X).Finite := hBfin.subset (cellsInside_subset_cellsMeeting hF₀)
  have hAmeas :
      μ (⋃ w ∈ hAfin.toFinset, {y : E | y - w ∈ F}) = (cellsInside L F X).ncard * μ F := by
    rw [measure_union_cells μ hFm hdisj
        (fun w hw ↦ (hAfin.mem_toFinset.mp hw).1), Set.ncard_eq_toFinset_card _ hAfin]
  have hBmeas :
      μ (⋃ w ∈ hBfin.toFinset, {y : E | y - w ∈ F}) = (cellsMeeting L F X).ncard * μ F := by
    rw [measure_union_cells μ hFm hdisj
        (fun w hw ↦ (hBfin.mem_toFinset.mp hw).1), Set.ncard_eq_toFinset_card _ hBfin]
  have hlow : ((cellsInside L F X).ncard : ℝ≥0∞) * μ F ≤ μ X := by
    rw [← hAmeas]
    exact measure_mono (Set.iUnion₂_subset fun w hw ↦ (hAfin.mem_toFinset.mp hw).2)
  have hup : μ X ≤ ((cellsMeeting L F X).ncard : ℝ≥0∞) * μ F := by
    rw [← hBmeas]
    refine measure_mono fun x hx ↦ ?_
    obtain ⟨w, hwL, hwF⟩ := hFe x
    exact Set.mem_iUnion₂.mpr ⟨w, hBfin.mem_toFinset.mpr ⟨hwL, ⟨x, hwF, hx⟩⟩, hwF⟩
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono hXb.measure_lt_top.ne hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  · have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFb.measure_lt_top.ne) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h

/-- **Counting lattice points by cells.**  Let `F` be a bounded measurable preconnected set
containing `0` whose lattice translates `w + F`, for `w` in a discrete `L`, tile `E`.  Then for
every bounded set `X` the number of lattice points of `X`, weighted by the volume of `F`, differs
from the volume of `X` by at most the volume of `F` times the number of lattice points in the
thickened frontier `frontier X + -F`.

The hypotheses on `F` say exactly that it is a fundamental domain of the shape a counting argument
uses: `hFu` and `hFe` are uniqueness and existence of the cell containing a point, `hF₀` puts a
lattice point in its own cell, and preconnectedness is what makes a cell straddling `X` meet its
frontier.  No regularity is asked of `X`, and none of `frontier X`: the boundary term is
identified here and estimated by the caller. -/
private theorem abs_ncard_inter_mul_sub_measureReal_le
    (hF₀ : (0 : E) ∈ F) (hFpc : IsPreconnected F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F)
    (hXb : IsBounded X) :
    |((X ∩ (L : Set E)).ncard : ℝ) * μ.real F - μ.real X| ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) * μ.real F := by
  have hBfin : (cellsMeeting L F X).Finite := finite_cellsMeeting hFb hXb
  have hAB : cellsInside L F X ⊆ cellsMeeting L F X := cellsInside_subset_cellsMeeting hF₀
  have hbadfin : ((frontier X + -F) ∩ (L : Set E)).Finite :=
    L.toAddSubgroup.finite_inter
      (isBounded_add (hXb.closure.subset frontier_subset_closure) hFb.neg)
  obtain ⟨h1, h2⟩ := ncard_cells_mul_measureReal_bounds (μ := μ) hF₀ hFb hFm hFu hFe hXb
  have hAX : cellsInside L F X ⊆ X ∩ (L : Set E) := fun w hw ↦
    ⟨hw.2 (mem_cell_self hF₀ w), hw.1⟩
  have hXB : X ∩ (L : Set E) ⊆ cellsMeeting L F X := fun w hw ↦
    ⟨hw.2, ⟨w, mem_cell_self hF₀ w, hw.1⟩⟩
  have hκ : (0 : ℝ) ≤ μ.real F := ENNReal.toReal_nonneg
  have h3 : ((cellsInside L F X).ncard : ℝ) ≤ ((X ∩ (L : Set E)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hAX (L.toAddSubgroup.finite_inter hXb))
  have h4 : ((X ∩ (L : Set E)).ncard : ℝ) ≤ ((cellsMeeting L F X).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hXB hBfin)
  have h5 : ((cellsMeeting L F X).ncard : ℝ) - (cellsInside L F X).ncard ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) := by
    have hle := Set.ncard_le_ncard (cellsMeeting_sdiff_subset hFpc) hbadfin
    rw [Set.ncard_sdiff hAB (hBfin.subset hAB)] at hle
    have hAle := Set.ncard_le_ncard hAB hBfin
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hAle] at hle
    linarith
  have e1 := mul_le_mul_of_nonneg_right h4 hκ
  have e2 := mul_le_mul_of_nonneg_right h3 hκ
  have e3 := mul_le_mul_of_nonneg_right h5 hκ
  rw [sub_mul] at e3
  rw [abs_le]
  constructor <;> linarith

end Counting

/-- The error in the unshifted lattice count has the order of the boundary. -/
theorem latticeBoundaryCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E} (hDb : IsBounded D)
    (boundary : TauCeti.IsLipschitzParametrizable (finrank ℝ E - 1) (frontier D)) :
    ∃ A ≥ (0 : ℝ), ∀ c : ℝ, 1 ≤ c →
      |(((c • D) ∩ (L : Set E)).ncard : ℝ) - μ.real D / ZLattice.covolume L μ * c ^ finrank ℝ E|
        ≤ A * c ^ (finrank ℝ E - 1) := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  set β := b.ofZLatticeBasis ℝ L with hβ
  set F := ZSpan.fundamentalDomain β with hF
  have hmem : ∀ w : E, w ∈ (L : Set E) ↔ w ∈ Submodule.span ℤ (Set.range β) := fun w ↦ by
    rw [hβ, b.ofZLatticeBasis_span ℝ]
    exact Iff.rfl
  have hF₀ : (0 : E) ∈ F := by simp [hF, ZSpan.mem_fundamentalDomain]
  have hFpc : IsPreconnected F := (ZSpan.convex_fundamentalDomain β).isPreconnected
  have hFb : IsBounded F := ZSpan.fundamentalDomain_isBounded β
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet β
  have hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F →
      w₁ = w₂ := fun _ w₁ h₁ w₂ h₂ k₁ k₂ ↦
    ZSpan.eq_of_sub_mem_fundamentalDomain β ((hmem w₁).mp h₁) ((hmem w₂).mp h₂) k₁ k₂
  have hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F := fun x ↦
    ⟨(ZSpan.floor β x : E), (hmem _).mpr (ZSpan.floor β x).property,
      ZSpan.fract_mem_fundamentalDomain β x⟩
  have hcov : ZLattice.covolume L μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
  obtain ⟨A, hA, bound⟩ := boundary.exists_ncard_smul_add_inter_le L.toAddSubgroup hFb.neg
  refine ⟨A, hA, fun c hc ↦ ?_⟩
  have hc0 := zero_lt_one.trans_le hc
  have vol : μ.real (c • D) = c ^ finrank ℝ E * μ.real D := by
    rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), measureReal_def]
  have err := abs_ncard_inter_mul_sub_measureReal_le (L := L) (μ := μ)
    hF₀ hFpc hFb hFm hFu hFe (hDb.smul₀ c)
  rw [vol, TauCeti.frontier_smul₀ hc0.ne' D] at err
  have pos : 0 < μ.real F := hcov ▸ ZLattice.covolume_pos L μ
  rw [hcov]
  apply le_of_mul_le_mul_right _ pos
  have scale (t : ℝ) : |t| * μ.real F = |t * μ.real F| := by rw [abs_mul, abs_of_pos pos]
  rw [scale, sub_mul,
    show μ.real D / μ.real F * c ^ finrank ℝ E * μ.real F = c ^ finrank ℝ E * μ.real D by
      field_simp]
  exact err.trans (mul_le_mul_of_nonneg_right (bound c hc) pos.le)

end DimensionGrowth
