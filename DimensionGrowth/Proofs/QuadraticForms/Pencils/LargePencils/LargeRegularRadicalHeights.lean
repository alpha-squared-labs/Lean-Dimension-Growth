/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineEightHessianWidth
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientCount
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilTenCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The regular-modulo-radical count on the original number-field box. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

/-- The regular member records both its kernel and the rank of the nonsingular quotient. -/
@[expose] def Pencil.positiveRegularKernel {k : Type} [Field k] {m : ℕ} (P : Pencil k m) : Prop :=
  P.regularModRadical ∧ 1 ≤ finrank k P.commonRadical ∧ finrank k P.commonRadical ≤ 3 ∧
    ∃ t : Vec k 2, t ≠ 0 ∧ (P.matrix t).mulVecLin.ker=P.commonRadical ∧
      4 ≤ (P.matrix t).rank ∧ (P.matrix t).rank + finrank k P.commonRadical = m

theorem regularRadical_pencilCases {K : Type} [Field K] [CharZero K] {n m : ℕ} {F : Poly K n}
    (pencil : pencilCase F m Pencil.regularModRadical) :
    pencilCase F m Pencil.regular ∨ pencilCase F m Pencil.positiveRegularKernel := by
  obtain ⟨P,eff,model,minimum,regular⟩ := pencil
  obtain ⟨t,nt,kernel,rk,sum⟩ := P.regularModRadical_rankDrop (by decide) minimum regular
  by_cases empty : finrank (Alg K) P.commonRadical=0
  · left
    have inj := LinearMap.ker_eq_bot.mp (kernel.trans (Submodule.finrank_eq_zero.mp empty))
    exact ⟨P,eff,model,minimum,t,Matrix.mulVec_injective_iff_isUnit.mp inj |>.map Matrix.detMonoidHom |>.ne_zero⟩
  · exact Or.inr ⟨P,eff,model,minimum,regular,by omega,
      P.commonRadical_finrank_le_three ((effective_baseChange F).trans eff) model,t,nt,kernel,rk,sum⟩

/-- The nine-effective-variable residual at the three possible ambient widths.
The lower endpoint uses the eight-row minor forced by the active radical.
At twelve coordinates the ninth Hessian minor vanishes identically. -/
@[expose] def largeRadicalNineMiddleAt (K : Type) [Field K] [NumberField K] (n : ℕ) (M : ℝ) :
    Family K n := fun F B ↦
      pencilCase F 7 Pencil.positiveRegularKernel ∧ ¬pencilCase F 7 Pencil.regular ∧
      B^(((n-9:ℕ):ℝ)/4) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧
      (n=12 → ∀ x, (hessian (geometric F) x).rank≤8) ∧ shortFree F (M*B)

@[expose] def largeRadicalNineMiddle : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 12 →
    ∃ M ≥ (1:ℝ), withEpsilon K n (largeRadicalNineMiddleAt K n M)

/-- The sharp residual discards every cubic having an ordinary regular presentation at the same width. -/
@[expose] def largeRadicalSharpResidual : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), sharp K n (fun F _ ↦
    ∃ m ≥ 8, pencilCase F m Pencil.positiveRegularKernel ∧ ¬pencilCase F m Pencil.regular)

private theorem full_twelve (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦
      (n=12 ∧ ∃ x,9≤(hessian (geometric F) x).rank) ∧ effective F=9 ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  by_cases twelve : n=12
  · subst n
    apply nineVariable_twelve_of_heavyFrames boxesAndGrid_proved
    intro A _
    refine ⟨1,le_rfl,?_⟩
    intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F geo B two ⟨⟨_,x,rk⟩,eff,_,_,heavy⟩
    have := nineHeavyFrame_originalHessian geo eff heavy x
    omega
  refine ⟨1,le_rfl,?_⟩
  intro ε _
  refine ⟨1,one_pos,?_⟩
  rintro F geo B two ⟨⟨eq,_⟩,_⟩
  exact (twelve eq).elim

/-- A ninth Hessian minor removes all heavy twelve-coordinate frames. The
remaining short-free boxes are bounded at every coefficient height. -/
theorem nineEffective_fullHessian_twelveShortFree (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ), withEpsilon K 12 (fun F B ↦ effective F=9 ∧
      (∃ x,9≤(hessian (geometric F) x).rank) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,low⟩ := full_twelve K 12
  refine ⟨M,one,((strongCoefficientCutoff_proved K 12).union low).monoFamily ?_⟩
  rintro F B geo ⟨eff,rank,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by decide,big⟩
  exact Or.inr ⟨⟨rfl,rank⟩,eff,le_of_not_ge big,free⟩

/-- In twelve original coordinates the two-dimensional common radical supplies the ninth
Hessian row, so the short-free branch is bounded through all coefficient heights. -/
theorem regularRadical_two_twelveShortFree (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ), withEpsilon K 12 (fun F B ↦
      pencilCase F 7 (fun P ↦ P.regularModRadical ∧ finrank (Alg K) P.commonRadical=2) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := nineEffective_fullHessian_twelveShortFree K
  exact ⟨M,one,count.monoFamily fun F B geo h ↦
    ⟨h.1.choose_spec.1,regularRadical_two_originalHessian geo h.1,h.2⟩⟩

/-- In original dimensions ten, eleven and twelve the low endpoint belongs to the
proved short-free estimate for all positive common radicals. -/
theorem regularRadical_nineLowerShortFree (K : Type) [Field K] [NumberField K]
    (n : ℕ) (lo : 10≤n) (hi : n≤12) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      pencilCase F 7 (fun P ↦ P.regularModRadical ∧ 1≤finrank (Alg K) P.commonRadical) ∧
      coeffHeight F≤B^(((n-9:ℕ):ℝ)/4) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,low⟩ := nineEffective_eightHessian_shortFree_atHeight K n lo hi
  exact ⟨M,one,low.monoFamily fun F B geo h ↦
    ⟨h.1.choose_spec.1,regularRadical_originalHessian geo h.1,h.2⟩⟩

private theorem nine_free (ordinary : Claim.largeRegularPencil) (middle : largeRadicalNineMiddle)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (lo : 10 ≤ n) :
    ∃ M ≥ (1:ℝ),withEpsilon K n (fun F B ↦ pencilCase F 7 Pencil.regularModRadical ∧ shortFree F (M*B)) := by
  by_cases hi : n≤12
  · obtain ⟨D,d,full⟩ := full_twelve K n
    obtain ⟨A,a,hessianLow⟩ := nineEffective_eightHessian_shortFree_atHeight K n lo hi
    obtain ⟨M,_,mid⟩ := middle K n lo hi
    refine ⟨max (max D A) M,d.trans ((le_max_left ..).trans (le_max_left ..)),?_⟩
    intro ε ep
    obtain ⟨C,pos,count⟩ := (((((strongCoefficientCutoff_proved K n).union full).union hessianLow).union
      (ordinary K n).1).union mid) ε ep
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨pencil,free⟩
    have shrink {c : ℝ} (h : c ≤ max (max D A) M) : shortFree F (c*B) := fun x hx ↦ free x
      ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
    apply count F geo B two
    by_cases big : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega,big⟩)))
    by_cases all : n=12 ∧ ∃ x,9≤(hessian (geometric F) x).rank
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨all,pencil.choose_spec.1,le_of_not_ge big,
        shrink ((le_max_left ..).trans (le_max_left ..))⟩)))
    by_cases reg : pencilCase F 7 Pencil.regular
    · exact Or.inl (Or.inr ⟨7,by decide,reg⟩)
    obtain ⟨P,eff,model,minimum,cond⟩ := (regularRadical_pencilCases pencil).resolve_left reg
    have eight := regularRadical_originalHessian geo ⟨P,eff,model,minimum,cond.1,cond.2.1⟩
    by_cases cheap : coeffHeight F ≤ B^(((n-9:ℕ):ℝ)/4)
    · exact Or.inl (Or.inl (Or.inr ⟨eff,eight,cheap,shrink ((le_max_right ..).trans (le_max_left ..))⟩))
    exact Or.inr ⟨⟨P,eff,model,minimum,cond⟩,reg,lt_of_not_ge cheap,lt_of_not_ge big,
      fun eq x ↦ Nat.le_of_lt_succ (lt_of_not_ge (fun high ↦ all ⟨eq,x,high⟩)),shrink (le_max_right ..)⟩
  obtain ⟨A,one,small⟩ := nineVariable_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
  refine ⟨A,one,((strongCoefficientCutoff_proved K n).union small).monoFamily ?_⟩
  rintro F B _ ⟨pencil,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  exact Or.inr ⟨pencil.choose_spec.1,le_of_not_ge big,free⟩

/-- A geometric condition on a seven-variable pencil survives every original
short-line quotient. Its effective-nine count follows from the short-free cases. -/
theorem ninePencil_of_shortFree (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (cond : Pencil (Alg K) 7 → Prop)
    (short : ∀ n, 10≤n → ∃ M≥(1:ℝ),withEpsilon K n
      (fun F B ↦ pencilCase F 7 cond ∧ shortFree F (M*B))) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ pencilCase F 7 cond) := by
  by_cases below : n<9
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F _ _ _ ⟨_,eff,_⟩
    have := effective_le_variables F
    omega
  obtain ⟨j,rfl⟩ : ∃ j,n=9+j := ⟨n-9,by omega⟩
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (seven K 8 ε h)
  have lift := fixedFamilyInduction K 9 0 (fun G ↦ pencilCase G 7 cond) (by decide)
    (base.monoFamily fun _ _ _ _ ↦ trivial)
  apply (lift ?_ j (Nat.zero_le _)).monoFamily
  · intro F _ _ pencil
    exact (pencilCase_effectivePresentation 7 cond F).mp pencil
  intro a _
  obtain ⟨M,one,free⟩ := short (9+a+1) (by omega)
  refine ⟨M,zero_lt_one.trans_le one,free.monoFamily ?_⟩
  exact fun F _ _ h ↦ ⟨(pencilCase_effectivePresentation 7 cond F).mpr h.1,h.2⟩

/-- Short-vector induction lifts the estimates from the three original ambient widths
to all effective-nine cones, including arbitrary-dimensional vertices. -/
theorem largeRadical_nine_of_middle (ordinary : Claim.largeRegularPencil) (seven : Claim.cubicSevenfolds)
    (middle : largeRadicalNineMiddle) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ pencilCase F 7 Pencil.regularModRadical) :=
  ninePencil_of_shortFree seven K Pencil.regularModRadical (nine_free ordinary middle K) n

/-- Over each fixed number field the sharp residual and the three strict middle intervals are
equivalent to the full `Claim.largeRegularModuloRadical` estimate under `Claim.largeRegularPencil`
and the sevenfold estimate. -/
theorem largeRegularModuloRadical_iff_originalRanges (ordinary : Claim.largeRegularPencil)
    (seven : Claim.cubicSevenfolds) :
    Claim.largeRegularModuloRadical ↔ largeRadicalNineMiddle ∧ largeRadicalSharpResidual := by
  constructor
  · intro all
    constructor
    · intro K _ _ n _ _
      refine ⟨1,le_rfl,((all K n).1).monoFamily ?_⟩
      rintro F _ _ ⟨⟨P,eff,model,minimum,h⟩,_⟩
      exact ⟨by omega,7,P,eff,model,minimum,h.1⟩
    · intro K _ _ n
      obtain ⟨C,pos,count⟩ := (all K n).2
      refine ⟨C,pos,?_⟩
      rintro F geo B two ⟨m,size,⟨P,eff,model,minimum,h⟩,_⟩
      exact count F geo B two ⟨by omega,m,P,eff,model,minimum,h.1⟩
  rintro ⟨mid,rest⟩ K _ _ n
  have high : sharp K n (fun F _ ↦ 10≤effective F ∧ ∃ m,pencilCase F m Pencil.regularModRadical) := by
    obtain ⟨C,pos,count⟩ := (ordinary K n).2
    obtain ⟨D,_,extra⟩ := rest K n
    refine ⟨max C D,lt_max_of_lt_left pos,?_⟩
    rintro F geo B two ⟨size,m,pencil⟩
    have large := pencil.choose_spec.1
    by_cases reg : pencilCase F m Pencil.regular
    · exact (count F geo B two ⟨m,by omega,reg⟩).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    exact (extra F geo B two ⟨m,by omega,(regularRadical_pencilCases pencil).resolve_left reg,reg⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  refine ⟨(high.withEpsilon.union (largeRadical_nine_of_middle ordinary seven mid K n)).monoFamily ?_,high⟩
  rintro F _ _ ⟨width,m,pencil⟩
  by_cases big : 10≤effective F
  · exact Or.inl ⟨big,m,pencil⟩
  have eq := pencil.choose_spec.1
  obtain rfl : m=7 := by omega
  exact Or.inr pencil

end DimensionGrowth
