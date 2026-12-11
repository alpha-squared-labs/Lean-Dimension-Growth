/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteLargeClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFibreGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingularPlanes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Counting the single-line family over a number field when an original
singular subspace of codimension four has height at most a multiple of B. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

@[expose] def smallSingularFourSpace {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (H : ℝ) : Prop :=
  ∃ S : Submodule K (Vec K n), finrank K S+4=n ∧ (S:Set _) ⊆ singularCone F ∧ planeHeight S ≤ H

theorem singleLine_smallSpaceProjective (K : Type) [Field K] [NumberField K]
    (n f : ℕ) (j : Fin f) (hn : 10 ≤ n) (D : ℝ) (unit : 1 ≤ D) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ singleLineFiniteModel f F ∧ coeffHeight F ≤ B ∧
      shortFree F (M*B) ∧ smallSingularFourSpace F (D*B)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨R,ro,project⟩ := projectiveBoxInCoordinates I
  refine ⟨R,ro,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := singularFourSpace_box_of_invariantSections K n hn D ε unit ep
  have rp := zero_lt_one.trans_le ro
  refine ⟨C*R^((n:ℝ)-2+ε),mul_pos cp (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨model,coeff,free,S,dim,sing,ht⟩
  have bp : 0 < B := by linarith
  have grow : B ≤ R*B := le_mul_of_one_le_left bp.le ro
  have cod := singleLineSmallFibres_singularCodim (f:=f) model
  have normal : ¬singularCodim F 1 := by
    obtain ⟨i,di,hi⟩ := cod
    rintro ⟨j,dj,hj⟩
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  obtain ⟨N,form,_,finite,_⟩ := model
  have raw := count F S (R*B) geo normal (two.trans grow) (coeff.trans grow) free dim sing
    (ht.trans (mul_le_mul_of_nonneg_left grow (zero_le_one.trans unit)))
    (N.genericallyFinite_sectionHessian (geo.1.map _) form finite j)
    (fun p hp high ↦ fun big low ↦ (singularFourSpace_lowPolarFibre geo.1 S dim sing (zeroBox F (R*B))
      (fun _ h ↦ h.2) p hp high big low).2)
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F = F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc]))⟩

/-- The ten-coordinate four-output middle interval can be restricted
to equations with no singular codimension-four space of height at most
a prescribed multiple of the original height. -/
theorem singleLineFourTen_iff_largeSpaces (K : Type) [Field K] [NumberField K]
    (D : ℝ) (unit : 1 ≤ D) : singleLineFourTenCount K ↔
    ∃ M ≥ (1:ℝ), withEpsilon K 10 (fun F B ↦ singleLineFiniteModel 4 F ∧
      B^(4/7:ℝ) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ¬smallSingularFourSpace F (D*B)) := by
  constructor
  · rintro ⟨M,mo,count⟩
    exact ⟨M,mo,count.monoFamily fun _ _ _ ⟨model,lo,hi,free,_⟩ ↦ ⟨model,lo,hi,free⟩⟩
  rintro ⟨A,ao,other⟩
  obtain ⟨M,mo,small⟩ := singleLine_smallSpaceProjective K 10 4 0 (by decide) D unit
  refine ⟨max A M,ao.trans (le_max_left ..),?_⟩
  intro ε ep
  obtain ⟨C,pos,count⟩ := (small.union other) ε ep
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨model,lo,hi,free⟩
  have one : 1 ≤ B := by linarith
  have shrink (s : ℝ) (bound : s ≤ max A M) : shortFree F (s*B) := fun x hx ↦
    free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right bound (by linarith))⟩
  apply count F geo B two
  by_cases found : smallSingularFourSpace F (D*B)
  · exact Or.inl ⟨model,hi.le.trans ((Real.rpow_le_rpow_of_exponent_le one
      (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)),shrink M (le_max_right ..),found⟩
  exact Or.inr ⟨model,lo,hi,shrink A (le_max_left ..),found⟩

theorem fiveSingleLineFinite_smallSpaceProjective (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (D : ℝ) (unit : 1 ≤ D) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ fiveSingleLineFiniteLevels F ∧ coeffHeight F ≤ B ∧
      shortFree F (M*B) ∧ smallSingularFourSpace F (D*B)) :=
  singleLine_smallSpaceProjective K n 5 0 hn D unit

/-- For each fixed height constant the remaining middle family consists
of cubics for which all original singular four-codimensional spaces
have height above the given multiple of the original height radius. -/
theorem fiveSingleLineRankOneMiddle_iff_largeSpaces (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (D : ℝ) (unit : 1 ≤ D) :
    fiveSingleLineMiddleCount K n (singleLineRankOneModel 5) 4 ↔
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ singleLineRankOneModel 5 F ∧
      B^(((n-9:ℕ):ℝ)/4) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ¬smallSingularFourSpace F (D*B)) := by
  constructor
  · rintro ⟨M,mo,count⟩
    exact ⟨M,mo,count.monoFamily fun _ _ _ ⟨c,m,l,h,s,_⟩ ↦ ⟨c,m,l,h,s⟩⟩
  rintro ⟨A,ao,other⟩
  obtain ⟨M,mo,small⟩ := fiveSingleLineFinite_smallSpaceProjective K n hn D unit
  refine ⟨max A M,ao.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (small.union other) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,model,lo,hi,free⟩
  have one : 1 ≤ B := by linarith
  have shrink (s : ℝ) (bound : s ≤ max A M) : shortFree F (s*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right bound (by linarith))⟩
  apply count F geo B two
  by_cases found : smallSingularFourSpace F (D*B)
  · obtain ⟨N,form,line,finite,fib,_⟩ := model
    have upper := (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact Or.inl ⟨⟨N,form,line,finite,fib⟩,hi.le.trans upper,shrink M (le_max_right ..),found⟩
  exact Or.inr ⟨cod,model,lo,hi,shrink A (le_max_left ..),found⟩

end DimensionGrowth
