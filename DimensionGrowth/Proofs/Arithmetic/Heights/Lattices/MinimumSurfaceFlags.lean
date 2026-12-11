/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.MarkedFlagIncidence

/-! Both prescribed lists in the same minimum frame. Only the
integrality and smoothness of the two initial sections are required;
the common kernel of the first r normals supplies the contained case. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem intersectionRank {K : Type} [Field K] {n a : ℕ} (P Q T : Submodule K (Vec K n))
    (p : P ≤ T) (q : Q ≤ T) (bound : a+finrank K T ≤ finrank K P+finrank K Q) :
    a ≤ finrank K (P ⊓ Q : Submodule K _) := by
  have := Submodule.finrank_mono (sup_le p q)
  have := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

private theorem dualIncidence {K : Type} [Field K] {n : ℕ} {P Q : Submodule K (Vec K n)}
    (h : P ≤ coordinateAnnihilator Q) : Q ≤ coordinateAnnihilator P :=
  (coordinateAnnihilator_involutive Q).symm.le.trans (annihilator_antitone h)

/-- The two index tests record the three incidences of the normal
space: an initial prefix, the annihilator of the line or plane, and
the full annihilator of the marked point. All indices are zero-based. -/
def lineFlagIndices (s : ℕ) (I : Fin (s+3) → Fin (s+6)) : Prop :=
  ∀ i, let k := (I i).val+1
    i.val+1 ≤ k ∧ (k ≤ s+1 ∨ (k ≤ s+5 ∧ i.val+1+(s+5) ≤ (s+3)+k))

def planeFlagIndices (s : ℕ) (J : Fin (s+3) → Fin (s+6)) : Prop :=
  ∀ i, let k := (J i).val+1
    i.val+1 ≤ k ∧ (k ≤ s ∨ (k ≤ s+3 ∧ i.val+2 ≤ k) ∨ k = s+6)

/-- The two marked sections have ambient vector ranks six and seven,
respectively, independently of the number of fixed initial normals. -/
def hasRegularMinimumSections {K : Type} [Field K] [NumberField K] {s : ℕ}
    (F : Poly K ((s+6)+1)) (p : Point K ((s+6)+1)) : Prop :=
  ∃ z : Fin (s+6) → Vec K ((s+6)+1), LinearIndependent K z ∧
    Submodule.span K (Set.range z) = coordinateAnnihilator (K ∙ p.rep) ∧
    (∀ i, z i ∈ integralBox K _ (pointNormalWidth p i)) ∧
    markedIntegralSection F (coordinateAnnihilator (normalPrefix z (s+1))) p.rep 6 ∧
    markedIntegralSection F (coordinateAnnihilator (normalPrefix z s)) p.rep 7

/-- The bound on the coefficients of the two lists is chosen before the
point, its minimum frame, the equation, and even the prefix length s. -/
theorem minimumSurfaceFlags_of_regularSections (K : Type) [Field K] [NumberField K] :
    ∃ E ≥ (1:ℝ), ∀ (s : ℕ) (I J : Fin (s+3) → Fin (s+6)), lineFlagIndices s I → planeFlagIndices s J →
      ∀ (F : Poly K ((s+6)+1)) (p : Point K ((s+6)+1)), F.IsHomogeneous 3 →
      hasRegularMinimumSections (s := s) F p → hasMinimumSurfaceFlags F p I J E := by
  classical
  obtain ⟨E,hE,select⟩ := boundedSurfaceFlag_of_prefixRanks K
  refine ⟨E,hE,?_⟩
  rintro s I J first second F p hom ⟨z,ind,span,box,lineSec,planeSec⟩
  let P := normalPrefix z
  let L := coordinateAnnihilator (P (s+5))
  let W := coordinateAnnihilator (P (s+3))
  have ord : Monotone P := normalPrefix_mono z
  have full : P (s+6) = coordinateAnnihilator (K ∙ p.rep) := (normalPrefix_full z).trans span
  have rk {a} (ha : a ≤ s+6) : finrank K (P a) = a := normalPrefix_rank z ind ha
  have through {a} (ha : a ≤ s+6) : p.rep ∈ coordinateAnnihilator (P a) := by
    have sub : P a ≤ coordinateAnnihilator (K ∙ p.rep) := (ord ha).trans_eq full
    exact (mem_coordinateAnnihilator _ _).mpr fun y hy ↦ (dotProduct_comm ..).trans
      ((mem_coordinateAnnihilator _ _).mp (sub hy) p.rep (Submodule.mem_span_singleton_self _))
  have dimL : finrank K L = 2 := by
    have h := coordinateAnnihilator_rank (P (s+5))
    rw [rk (by omega)] at h
    change s+5 + finrank K L = (s+6)+1 at h; omega
  have dimW : finrank K W = 4 := by
    have h := coordinateAnnihilator_rank (P (s+3))
    rw [rk (by omega)] at h
    change s+3 + finrank K W = (s+6)+1 at h; omega
  refine ⟨z,ind,span,box,?_⟩
  by_cases contained : ∀ x ∈ W, eval x F = 0
  · exact ⟨containedPrefix_admissible z ind I (by omega) (fun i ↦ Nat.le_of_succ_le_succ (first i).1) hE F contained,
      containedPrefix_admissible z ind J (by omega) (fun i ↦ Nat.le_of_succ_le_succ (second i).1) hE F contained⟩
  have annRank {U : Submodule K (Vec K ((s+6)+1))} (good : integralCubicFrameOn F U) :
      finrank K (coordinateAnnihilator U) = s+3 := by
    have := coordinateAnnihilator_rank U
    have := integralCubicFrame_rank good
    omega
  constructor
  · obtain ⟨U,good,below,above⟩ := markedFlag_lineIncidence lineSec (by decide) dimL
      (annihilator_antitone (ord (show s+1 ≤ s+5 by omega))) (through (by omega)) p.rep_ne_zero
    let N := coordinateAnnihilator U
    have lo : P (s+1) ≤ N := dualIncidence above
    have hi : N ≤ P (s+5) := (annihilator_antitone below).trans_eq (coordinateAnnihilator_involutive (P (s+5)))
    apply select _ (s+2) _ (by omega) F hom z I U good
    intro i
    let k := (I i).val+1
    change i.val+1 ≤ finrank K (N ⊓ P k : Submodule K _)
    obtain ⟨size,h | ⟨h,fit⟩⟩ := first i
    · rw [inf_eq_right.mpr ((ord h).trans lo),rk (show k ≤ s+6 from h.trans (by omega))]
      exact size
    · apply intersectionRank N (P k) (P (s+5)) hi (ord h)
      rw [rk (by omega),rk (show k ≤ s+6 from h.trans (by omega)),show finrank K N = s+3 from annRank good]
      exact fit
  · push Not at contained
    obtain ⟨T,U,dim,xT,tW,tU,above,good⟩ := markedFlag_planeIncidence planeSec (by decide) dimW
      (annihilator_antitone (ord (show s ≤ s+3 by omega))) (through (by omega)) contained
    let N := coordinateAnnihilator U
    have lo : P s ≤ N := dualIncidence above
    have hi : N ≤ P (s+6) := by
      rw [full]; exact annihilator_antitone (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (tU xT)))
    have base : P (s+3) ≤ coordinateAnnihilator T := dualIncidence tW
    have cap : finrank K (coordinateAnnihilator T) = s+4 := by have := coordinateAnnihilator_rank T; omega
    apply select _ (s+2) _ (by omega) F hom z J U good
    intro i
    let k := (J i).val+1
    change i.val+1 ≤ finrank K (N ⊓ P k : Submodule K _)
    obtain ⟨size,h | ⟨h,fit⟩ | last⟩ := second i
    · rw [inf_eq_right.mpr ((ord h).trans lo),rk (show k ≤ s+6 from h.trans (by omega))]
      exact size
    · apply intersectionRank N (P k) (coordinateAnnihilator T) (annihilator_antitone tU) ((ord h).trans base)
      rw [cap,rk (show k ≤ s+6 from h.trans (by omega)),show finrank K N = s+3 from annRank good]
      omega
    · change k = s+6 at last
      rw [last,inf_eq_left.mpr hi,show finrank K N = s+3 from annRank good]
      exact i.isLt

theorem fivefoldFlag_indices : lineFlagIndices 0 ![0,3,4] ∧ planeFlagIndices 0 ![1,2,5] := by
  unfold lineFlagIndices planeFlagIndices; decide
theorem sixfoldFlag_indices : lineFlagIndices 1 ![0,1,4,5] ∧ planeFlagIndices 1 ![0,2,3,6] := by
  unfold lineFlagIndices planeFlagIndices; decide
theorem sevenfoldFlag_indices : lineFlagIndices 2 ![0,1,2,5,6] ∧ planeFlagIndices 2 ![0,1,3,4,7] := by
  unfold lineFlagIndices planeFlagIndices; decide

/-- The required original Plücker cutoff at each point with regular
initial sections, including the lists and exponent for the sevenfold count with large Gauss image. -/
theorem regularMinimum_originalCutoff (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (s : ℕ) (I J : Fin (s+3) → Fin (s+6)) (first : lineFlagIndices s I) (second : planeFlagIndices s J)
    {q : ℝ} (nonneg : 0 ≤ q) (width : pairedFlagWidthBound I J q) :
    ∃ A ≥ (1:ℝ), ∀ (F : Poly K ((s+6)+1)) (p : Point K ((s+6)+1)) (B : ℝ),
      F.IsHomogeneous 3 → 1 ≤ B → p.mulHeight ≤ B → hasRegularMinimumSections (s := s) F p →
      smallSurface F p.rep (A*B^q) := by
  obtain ⟨E,hE,flags⟩ := minimumSurfaceFlags_of_regularSections K
  obtain ⟨A,hA,hit⟩ := pairedFlags_originalCutoff lattice K _ _ (by omega) I J hE nonneg width
  exact ⟨A,hA,fun F p B hom hb hp regular ↦ hit F p B hb hp (flags s I J first second F p hom regular)⟩

/-- The remaining arithmetic estimate concerns only the initial
sections of the original minimum frame. There is no choice of a
surface, a normal coefficient grid, or a Plücker cutoff in its hypotheses. -/
def regularMinimumExceptionCount (K : Type) [Field K] [NumberField K] (s : ℕ) (η : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ (F : Poly K ((s+6)+1)) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F →
    2 ≤ B → CardBound {p ∈ atHeight (hypersurface F) B | ¬hasRegularMinimumSections (s := s) F p}
      (C*B^((((s+6:ℕ):ℝ)+1)-2+η))

theorem minimumFlagExceptions_of_regularSections {K : Type} [Field K] [NumberField K]
    {s : ℕ} {I J : Fin (s+3) → Fin (s+6)} (first : lineFlagIndices s I) (second : planeFlagIndices s J)
    {η : ℝ} (count : regularMinimumExceptionCount K s η) :
    minimumFlagExceptionCount K (s+6) (s+3) I J η := by
  obtain ⟨E,hE,flags⟩ := minimumSurfaceFlags_of_regularSections K
  obtain ⟨C,hC,bound⟩ := count
  refine ⟨E,C,hE,hC,?_⟩
  intro F B geo normal rank hB
  exact (bound F B geo normal rank hB).subset fun p hp ↦
    ⟨hp.1,fun regular ↦ hp.2 (flags s I J first second F p geo.1 regular)⟩

end DimensionGrowth
