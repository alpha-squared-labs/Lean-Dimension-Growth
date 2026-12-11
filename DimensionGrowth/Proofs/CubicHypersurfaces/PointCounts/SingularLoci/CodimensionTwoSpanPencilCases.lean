/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanResidual
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilTenCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryResidualHessianCount

/-! Arithmetic alternatives for the eight-effective-variable part of the count for codimension-two
spans of maximal singular components. -/

public noncomputable section
namespace DimensionGrowth

/-- In eleven original coordinates the remaining equations have a nonzero
binary cubic on one side of a Segre trilinear form. The same holds in ten
coordinates up to and including the four-sevenths coefficient cutoff. -/
@[expose] def eightSpanPencilFamily {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : ℝ) : Family K n := fun F B ↦
  eightSpanResidualFamily M F B ∧ ¬pencilCase F 6 sixActiveRadical ∧
    ¬determinantSection (geometric F) 1 ∧
    ((n=10 ∧ B^(4/7:ℝ)<coeffHeight F ∧ pencilCase F 6 Pencil.regular) ∨
     (¬pencilCase F 6 Pencil.regularModRadical ∧ spanCase F 4 ∧
      pencilCase F 6 (fun P ↦ P.hasIsotropicFour ∧ ∀ t,(P.matrix t).rank≤4) ∧
      geomNormal F 4 4 NormalForms.hasResidualBaseLine ∧
      ((n=10 ∧ B^(4/7:ℝ)<coeffHeight F) ∨ nonzeroBinaryResidualSegre (geometric F))))

@[expose] def eightSpanPencilCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
    ∃ M ≥ (1:ℝ), withEpsilon K n (eightSpanPencilFamily M)

private theorem eightSpanPencilFamily_binary_of_width {K : Type} [Field K] [NumberField K] {n : ℕ}
    {A B : ℝ} {F : Poly K n} (family : eightSpanPencilFamily A F B)
    (width : ¬(n=10 ∧ B^(4/7:ℝ)<coeffHeight F)) : nonzeroBinaryResidualSegre (geometric F) := by
  rcases family.2.2.2 with ⟨ten,above,_⟩|⟨_,_,_,_,high|binary⟩
  · exact (width ⟨ten,above⟩).elim
  · exact (width high).elim
  · exact binary

/-- Every member left in eleven original coordinates has a nonzero
binary perturbation, throughout the remaining coefficient-height interval. -/
theorem eightSpanPencilFamily_eleven_binary {K : Type} [Field K] [NumberField K]
    {A B : ℝ} {F : Poly K 11} (family : eightSpanPencilFamily A F B) :
    nonzeroBinaryResidualSegre (geometric F) :=
  eightSpanPencilFamily_binary_of_width family (fun h ↦ (by decide : (11:ℕ)≠10) h.1)

/-- In ten original coordinates the four-sevenths endpoint belongs to
the range where a nonzero binary perturbation is forced. -/
theorem eightSpanPencilFamily_tenLower_binary {K : Type} [Field K] [NumberField K]
    {A B : ℝ} {F : Poly K 10} (family : eightSpanPencilFamily A F B) (height : coeffHeight F≤B^(4/7:ℝ)) :
    nonzeroBinaryResidualSegre (geometric F) :=
  eightSpanPencilFamily_binary_of_width family (fun h ↦ (not_lt_of_ge height) h.2)

/-- All remaining eleven-coordinate equations have the uniform estimate in
the original box. -/
theorem eightSpanPencil_eleven_count (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ),withEpsilon K 11 (eightSpanPencilFamily A) := by
  obtain ⟨A,one,count⟩ := binaryResidualSegre_elevenShortFree K
  refine ⟨A,one,count.monoFamily ?_⟩
  exact fun _ _ _ h ↦ ⟨h.1.1,eightSpanPencilFamily_eleven_binary h,h.1.2.2.2.2.2.1⟩

theorem eightSpanPencil_tenLower_count (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ),withEpsilon K 10 (fun F B ↦ eightSpanPencilFamily A F B ∧ coeffHeight F≤B^(4/7:ℝ)) := by
  obtain ⟨A,one,count⟩ := binaryResidualSegre_tenLowerShortFree K
  refine ⟨A,one,count.monoFamily ?_⟩
  rintro F B _ ⟨h,height⟩
  exact ⟨h.1.1,eightSpanPencilFamily_tenLower_binary h height,height,h.1.2.2.2.2.2.1⟩

/-- In the eight-effective-variable branch of `Claim.codimensionTwoSpan` the arithmetic
input now has ten original coordinates and the strict height interval
between the four-sevenths and nineteen-twenty-fifths powers. -/
@[expose] def eightSpanTenHighCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],∃ A≥(1:ℝ),withEpsilon K 10
    (fun F B ↦ eightSpanPencilFamily A F B ∧ B^(4/7:ℝ)<coeffHeight F)

private theorem eightSpanPencilFamily_shrink {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {A D B : ℝ} (h : eightSpanPencilFamily A F B) (le : D≤A) (pos : 0≤B) :
    eightSpanPencilFamily D F B := by
  obtain ⟨⟨eff,cod,span,lo,hi,free,next⟩,rest⟩ := h
  refine ⟨⟨eff,cod,span,lo,hi,?_,next⟩,rest⟩
  exact fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le pos)⟩

theorem eightSpanPencilCount_iff_tenHigh : eightSpanPencilCount ↔ eightSpanTenHighCount := by
  constructor
  · intro all K _ _
    obtain ⟨A,one,count⟩ := all K 10 (by decide) (by decide)
    exact ⟨A,one,count.monoFamily fun _ _ _ h ↦ h.1⟩
  intro high K _ _ n lo hi
  rcases (show n=10 ∨ n=11 by omega) with rfl|rfl
  · obtain ⟨A,one,low⟩ := eightSpanPencil_tenLower_count K
    obtain ⟨D,_,upper⟩ := high K
    refine ⟨max A D,one.trans (le_max_left ..),?_⟩
    intro ε ep
    obtain ⟨C,cp,bound⟩ := (low.union upper) ε ep
    refine ⟨C,cp,?_⟩
    intro F geo B two h
    apply bound F geo B two
    by_cases height : coeffHeight F≤B^(4/7:ℝ)
    · exact Or.inl ⟨eightSpanPencilFamily_shrink h (le_max_left ..) (by linarith),height⟩
    · exact Or.inr ⟨eightSpanPencilFamily_shrink h (le_max_right ..) (by linarith),lt_of_not_ge height⟩
  · exact eightSpanPencil_eleven_count K

/-- The positive common-radical count is uniform in the coefficient height
and original vertex. The other branches retain the original short-free radius. -/
theorem eightSpanResidual_iff_pencilCases
    (active : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ pencilCase F 6 sixActiveRadical))
    (segre : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    eightSpanResidualCount ↔ eightSpanPencilCount := by
  constructor
  · intro all K _ _ n lo hi
    obtain ⟨M,one,count⟩ := all K n lo hi
    exact ⟨M,one,count.monoFamily fun _ _ _ h ↦ h.1⟩
  intro cases K _ _ n lo hi
  obtain ⟨M,one,count⟩ := cases K n lo hi
  refine ⟨M,one,((segre K n).withEpsilon.union ((active K n).union count)).monoFamily ?_⟩
  intro F B geo family
  by_cases base : determinantSection (geometric F) 1
  · exact Or.inl base
  apply Or.inr
  by_cases act : pencilCase F 6 sixActiveRadical
  · exact Or.inl act
  refine Or.inr ⟨family,act,base,?_⟩
  obtain ⟨eff,cod,span,_,_,_,_,outside,height,kind⟩ := family
  by_cases regular : pencilCase F 6 Pencil.regularModRadical
  · obtain ⟨P,rank,model,minRank,reg⟩ := regular
    rcases P.six_regularRadical_alternatives minRank reg with unit | radical
    · have pure : pencilCase F 6 Pencil.regular := ⟨P,rank,model,minRank,unit⟩
      obtain ⟨ten,above⟩ := height (regularPencil_originalHessian geo.1 pure)
      exact Or.inl ⟨ten,above,pure⟩
    · exact (act ⟨P,rank,model,minRank,radical⟩).elim
  have lowRank := eightSpan_isotropicPencil geo eff cod span regular outside
  have fourfold : pencilCase F 6 Pencil.hasIsotropicFour := by
    obtain ⟨P,rank,model,minRank,four,_⟩ := lowRank
    exact ⟨P,rank,model,minRank,four⟩
  refine Or.inr ⟨regular,kind.resolve_left regular,lowRank,
    isotropicPencil_geomNormalBaseLine geo fourfold,?_⟩
  rcases isotropicPencil_hessian_or_binarySegre geo fourfold with ⟨x,_,rk⟩ | binary
  · exact Or.inl (height ⟨x,rk⟩)
  · exact Or.inr (binaryResidualSegre_nonzero binary base)

end DimensionGrowth
