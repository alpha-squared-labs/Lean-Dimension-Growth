/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargeRegularRadicalHeights
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilFullHessian
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction

/-! Effective-nine ordinary regular pencils in the original number-field height. -/
public noncomputable section
namespace DimensionGrowth

/-- A determinant-open member of any ordinary regular pencil gives a full
effective Hessian minor on the original cubic. -/
theorem ordinaryRegular_originalHessian {K : Type} [Field K] [CharZero K] {m n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (pencil : pencilCase F m Pencil.regular) :
    ∃ z,m+2≤(hessian (geometric F) z).rank := by
  obtain ⟨P,_,model,minimum,regular⟩ := pencil
  exact P.regular_fullHessian_allWidths (hom.map _) model minimum regular

/-- For seven tangent variables only original ambients ten and eleven occur. -/
@[expose] def ordinaryRegularNineMiddle : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ pencilCase F 7 Pencil.regular ∧
      B^(((n-9:ℕ):ℝ)/4)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B))

/-- The entire effective-nine ordinary regular pencil count lifts from the two
strict middle ranges. Every vertex is counted in the original coordinates. -/
theorem largeRegular_nine_of_middle (seven : Claim.cubicSevenfolds) (middle : ordinaryRegularNineMiddle)
    (K : Type) [Field K] [NumberField K] (N : ℕ) :
    withEpsilon K N (fun F _ ↦ pencilCase F 7 Pencil.regular) := by
  apply ninePencil_of_shortFree seven K Pencil.regular _ N
  intro n lo
  by_cases small : n≤11
  · obtain ⟨D,d,low⟩ := nineEffective_eightHessian_shortFree_atHeight K n lo (by omega)
    obtain ⟨M,_,mid⟩ := middle K n lo small
    refine ⟨max D M,d.trans (le_max_left ..),?_⟩
    intro ε ep
    obtain ⟨C,pos,count⟩ := (((strongCoefficientCutoff_proved K n).union low).union mid) ε ep
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨pencil,free⟩
    have shrink {c : ℝ} (h : c ≤ max D M) : shortFree F (c*B) := fun x hx ↦ free x
      ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
    apply count F geo B two
    by_cases big : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl ⟨by omega,big⟩)
    by_cases cheap : coeffHeight F≤B^(((n-9:ℕ):ℝ)/4)
    · obtain ⟨x,rk⟩ := ordinaryRegular_originalHessian geo.1 pencil
      exact Or.inl (Or.inr ⟨pencil.choose_spec.1,⟨x,by omega⟩,cheap,shrink (le_max_left ..)⟩)
    exact Or.inr ⟨pencil,lt_of_not_ge cheap,lt_of_not_ge big,shrink (le_max_right ..)⟩
  by_cases twelve : n=12
  · subst n
    obtain ⟨M,one,count⟩ := nineEffective_fullHessian_twelveShortFree K
    exact ⟨M,one,count.monoFamily fun F B geo h ↦
      ⟨h.1.choose_spec.1,ordinaryRegular_originalHessian geo.1 h.1,h.2⟩⟩
  obtain ⟨D,one,low⟩ := nineVariable_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
  refine ⟨D,one,((strongCoefficientCutoff_proved K n).union low).monoFamily ?_⟩
  rintro F B _ ⟨pencil,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  exact Or.inr ⟨pencil.choose_spec.1,le_of_not_ge big,free⟩

/-- The count for large regular pencils separates into its sharp high-dimensional estimate and the
strict middle ranges in original ambients ten and eleven. -/
theorem largeRegularPencil_iff_originalRanges (seven : Claim.cubicSevenfolds) :
    Claim.largeRegularPencil ↔ ordinaryRegularNineMiddle ∧
      ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), sharp K n (fun F _ ↦ ∃ m≥8,pencilCase F m Pencil.regular) := by
  constructor
  · intro all
    exact ⟨fun K _ _ n _ _ ↦ ⟨1,le_rfl,((all K n).1).monoFamily fun _ _ _ h ↦ ⟨7,le_rfl,h.1⟩⟩,
      fun K _ _ n ↦ (all K n).2⟩
  rintro ⟨mid,high⟩ K _ _ n
  refine ⟨((high K n).withEpsilon.union (largeRegular_nine_of_middle seven mid K n)).monoFamily ?_,high K n⟩
  rintro F _ _ ⟨m,lower,pencil⟩
  by_cases large : 8≤m
  · exact Or.inl ⟨m,large,pencil⟩
  obtain rfl : m=7 := by omega
  exact Or.inr pencil

end DimensionGrowth
