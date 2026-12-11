/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.ZeroOutputInvariantSpaces
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Outer reductions for the last quadric span in the quadric-span count in effective rank at
least ten and the quadric-span count in effective rank nine. The remaining estimate is quantified
only over flags carrying a nonzero binary output. All its short-vector radii are fixed before the
cubic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem normalFlag_positiveOutput_iff {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    {S H : Submodule k (Vec k n)} (inc : S ≤ H) :
    (¬ S ≤ sectionVertexSpace F H) ↔ ∃ d ∈ S, ∃ x ∈ H, eval x (polar F d) ≠ 0 := by
  classical
  constructor
  · intro nonzero
    by_contra! allZero
    exact nonzero (fun v hv ↦ ⟨inc hv,allZero v hv⟩)
  · rintro ⟨v,hv,x,hx,nonzero⟩ allZero
    exact nonzero ((allZero hv).2 x hx)

/-- A positive rank on the original flag is the only remaining output case
after the zero-output count, uniformly in any family of effective ranks. -/
theorem quadricSpan_shortFree_of_positiveFlags (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (P : ℕ → Prop) (rank : ∀ s, P s → 8 ≤ s)
    (positive : ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ P (effective F) ∧ singularCodim F 3 ∧
      quadricSpan F ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
        positiveBinaryFlag (geometric F) (baseSpace H))) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ P (effective F) ∧ singularCodim F 3 ∧
      quadricSpan F ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  obtain ⟨a,ha,pos⟩ := positive
  obtain ⟨b,_,zeros⟩ := zeroOutput_invariantProjective sectionBound K n hn
  refine ⟨max a b,ha.trans (le_max_left ..),?_⟩
  intro η hη
  obtain ⟨C,hC,count⟩ := (pos.union zeros) η hη
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,span,low,free⟩
  have shrink {r : ℝ} (h : r ≤ max a b) : shortFree F (r*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
  obtain ⟨H,_,_,_,components,S,A,R,size,rk,flag⟩ := flags.1 K n F geo (rank _ eff) cod span
  apply count F geo B big
  by_cases zero : S ≤ sectionVertexSpace (geometric F) (baseSpace H)
  · exact Or.inr ⟨cod,low,shrink (le_max_right ..),H,A,S,R,flag,size,rk,zero⟩
  exact Or.inl ⟨eff,cod,span,low,shrink (le_max_left ..),H,components,A,S,R,flag,size,rk,
    (normalFlag_positiveOutput_iff flag.2.1).mp zero⟩

theorem fullRank_shortFree {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} (full : effective F=n) (t : ℝ) : shortFree F t := by
  let L := Fintype.linearCombination K fun i ↦ pderiv i F
  have d : effective F+finrank K L.ker=n := (vertex_kernel_rank F).2
  have ker : L.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro x hx
  have mem := hx.1
  rw [(vertex_kernel_rank F).1] at mem
  exact (Submodule.mem_bot K).mp (ker ▸ (show x ∈ L.ker from mem))

/-- Fixed effective rank at least nine. The sevenfold estimate is needed
only at rank nine with zero vertex. Every higher effective rank uses the
same short-free estimate already in its vertex-free initial dimension. -/
theorem quadricSpan_fixedRank_of_shortFree (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (K : Type) [Field K] [NumberField K] (s : ℕ) (hs : 9 ≤ s)
    (nine : s=9 → withEpsilon K 9 (fun _ _ ↦ True))
    (residual : ∀ m ≥ 10, ∃ M ≥ (1:ℝ), withEpsilon K m (fun F B ↦ effective F=s ∧ singularCodim F 3 ∧
      quadricSpan F ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B))) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F) := by
  let P (G : Poly K s) := effective G=s ∧ singularCodim G 3 ∧ quadricSpan G
  let family (m : ℕ) (F : Poly K m) := ∃ G : Poly K s, P G ∧ presents F (fun x ↦ eval x G)
  have reduced (m : ℕ) (hm : 10 ≤ m) :
      ∃ M > (0:ℝ), withEpsilon K m (fun F B ↦ family m F ∧ shortFree F (M*B)) := by
    obtain ⟨M,hM,points⟩ := residual m hm
    refine ⟨M,zero_lt_one.trans_le hM,((strong K m).union points).monoFamily ?_⟩
    rintro F B geo ⟨model,free⟩
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    obtain ⟨eff,cod,span⟩ := (quadricSpan_presentation_iff s F geo).mpr model
    exact Or.inr ⟨eff,cod,span,le_of_not_ge high,free⟩
  have start : withEpsilon K s (fun F _ ↦ family s F) := by
    by_cases d : s=9
    · have all : withEpsilon K s (fun _ _ ↦ True) := d ▸ nine d
      exact all.monoFamily fun _ _ _ _ ↦ trivial
    obtain ⟨M,_,pts⟩ := reduced s (by omega)
    exact pts.monoFamily fun F _ geo model ↦
      ⟨model,fullRank_shortFree ((quadricSpan_presentation_iff s F geo).mpr model).1 _⟩
  by_cases inRange : s ≤ n
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le inRange
    have all := ind K s 0 P (by omega) (by simpa using start)
      (fun a _ ↦ reduced _ (by omega)) a (Nat.zero_le _)
    exact all.monoFamily fun F _ geo member ↦ (quadricSpan_presentation_iff s F geo).mp member
  intro ε _
  refine ⟨1,zero_lt_one,?_⟩
  rintro F _ _ _ ⟨eff,_⟩
  have := effective_le_variables F
  omega

theorem nineVariableQuadricSpan_of_positiveFlags (seven : Claim.cubicSevenfolds)
    (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (sectionBound : Claim.invariantVertexSmallHeight)
    (positive : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=9 ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
        ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
          positiveBinaryFlag (geometric F) (baseSpace H))) : Claim.nineVariableQuadricSpan := by
  intro K _ _ n
  apply quadricSpan_fixedRank_of_shortFree ind strong K 9 le_rfl
  · exact fun _ ε pos ↦ cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
  · exact fun m hm ↦ quadricSpan_shortFree_of_positiveFlags flags sectionBound K m hm (·=9) (by omega) (positive K m hm)

/-- The short-vector radius and the counting constant may be chosen at fixed
effective rank. Only finitely many such ranks occur in the target space. -/
theorem largeQuadricSpan_of_fixedPositiveFlags (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight)
    (positive : ∀ (K : Type) [Field K] [NumberField K] (n s : ℕ), 10 ≤ s → s ≤ n →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
        ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
          positiveBinaryFlag (geometric F) (baseSpace H))) : Claim.largeQuadricSpan := by
  intro K _ _ n
  have fixed (s : ℕ) (hs : 10 ≤ s) : withEpsilon K n (fun F _ ↦ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F) := by
    apply quadricSpan_fixedRank_of_shortFree ind strong K s (by omega) (by omega)
    intro m hm
    by_cases fit : s ≤ m
    · exact quadricSpan_shortFree_of_positiveFlags flags sectionBound K m hm (·=s) (by omega)
        (positive K m s hs fit)
    refine ⟨1,le_rfl,fun η _ ↦ ⟨1,one_pos,?_⟩⟩
    rintro F _ _ _ ⟨rank,_⟩
    exact (fit (rank ▸ effective_le_variables F)).elim
  have up (m : ℕ) : withEpsilon K n (fun F _ ↦ 10 ≤ effective F ∧ effective F ≤ m ∧ singularCodim F 3 ∧ quadricSpan F) := by
    induction m with
    | zero =>
      intro ε _
      refine ⟨1,zero_lt_one,?_⟩
      rintro F _ _ _ ⟨lo,hi,_⟩
      omega
    | succ m ih =>
      by_cases lo : 10 ≤ m+1
      · apply (ih.union (fixed _ lo)).monoFamily
        rintro F _ _ ⟨rank,cap,rest⟩
        by_cases prev : effective F ≤ m
        · exact Or.inl ⟨rank,prev,rest⟩
        exact Or.inr ⟨by omega,rest⟩
      apply ih.monoFamily
      rintro F _ _ ⟨rank,cap,rest⟩
      omega
  exact (up n).monoFamily fun F _ _ h ↦ ⟨h.1,effective_le_variables F,h.2⟩

theorem largeQuadricSpan_of_positiveFlags (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight)
    (positive : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ 10 ≤ effective F ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
        ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
          positiveBinaryFlag (geometric F) (baseSpace H))) : Claim.largeQuadricSpan := by
  apply largeQuadricSpan_of_fixedPositiveFlags ind strong flags sectionBound
  intro K _ _ n s hs fit
  obtain ⟨M,one,points⟩ := positive K n (hs.trans fit)
  exact ⟨M,one,points.monoFamily fun _ _ _ h ↦ ⟨h.1 ▸ hs,h.2⟩⟩

end DimensionGrowth
