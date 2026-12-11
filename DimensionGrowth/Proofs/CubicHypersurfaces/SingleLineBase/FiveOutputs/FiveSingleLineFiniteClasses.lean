/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteTwelve
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.FourNormalPolarClasses
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IrreduciblePolarClassCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The `23/25` height bound pays for every original-box fibre whose
actual differences have rank at most five. Rank-three polars and
irreducible polar classes already have uniform estimates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Points left in a fixed original box. Their actual differences span at
least six directions, every Hessian there has rank at most two, and the
class is outside the irreducible-polar point count. -/
@[expose] def fiveSingleLineFinite_remainingPoints {K : Type} [Field K] [NumberField K]
    (F : Poly K 12) (S : Submodule K (Vec K 12)) (B : ℝ) : Set (Vec K 12) :=
  {x∈zeroBox F B | 6≤finrank K (quotientFibreSpan S (zeroBox F B) x) ∧
    (∀ h∈quotientFibreSpan S (zeroBox F B) x,(hessian F h).rank≤2) ∧
    x∉irreduciblePolarClassPoints F S (zeroBox F B)}

/-- All other points have a coefficient-uniform count at the original
box width. A low-dimensional class has at most `O(B^5)` points and
its possible images cost `O(B^4 H(S))`. -/
theorem fiveSingleLineFinite_countedClasses (K : Type) [Field K] [NumberField K]
    (D ε : ℝ) (unit : 1≤D) (ep : 0<ε) : ∃ C>(0:ℝ), ∀ (F : Poly K 12) (S : Submodule K (Vec K 12)) (B : ℝ),
      F.IsHomogeneous 3 → (S:Set _)⊆singularCone F → finrank K S+4=12 → 2≤B → planeHeight S≤D*B →
      CardBound (zeroBox F B \ fiveSingleLineFinite_remainingPoints F S B) (C*B^(10+ε)) := by
  classical
  obtain ⟨c,cp,classes⟩ := smallRadical_quotientClasses K 12 4
  obtain ⟨d,dp,packing⟩ := differenceClass_packing K 12
  obtain ⟨a,ap,regular⟩ := regularPolarClass_count K 12 ε ep
  obtain ⟨e,eqp,irreducible⟩ := irreduciblePolarClass_count K 12 ε ep
  refine ⟨c*D*d+(a+e),by positivity,?_⟩
  intro F S B hom inside rank two ht
  let X := zeroBox F B
  let Y := {p∈X | finrank K (quotientFibreSpan S X p)≤5}
  let I := S.mkQ '' Y
  let part (q : I) := {x∈Y | S.mkQ x=q.val}
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have inc : Y⊆integralBox K 12 B := fun _ hx ↦ hx.1.1
  have indices := (classes S B rank one).subset (Set.image_mono inc)
  have each (q : I) : CardBound (part q) (d*B^5) := by
    obtain ⟨p,hp,kq⟩ := q.property
    have pack := (packing S X B one (fun _ h ↦ h.1) p hp.1).subset
      (S:=part q) (fun _ h ↦ ⟨h.1.1,h.2.trans kq.symm⟩)
    apply pack.weaken
    apply (div_le_self (by positivity) (Height.one_le_mulHeight _)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hp.2) dp.le
  have low := cardBound_of_set_cover indices Y part (fun x hx ↦ ⟨⟨_,x,hx,rfl⟩,hx,rfl⟩) (by positivity) each
  have limited : CardBound Y ((c*D*d)*B^(10+ε)) := low.weaken (by
    calc c*planeHeight S*B^4*(d*B^5) ≤ c*(D*B)*B^4*(d*B^5) := by gcongr
         _ = c*D*d*B^(10:ℕ) := by ring
         _ ≤ _ := by rw [←Real.rpow_natCast]; gcongr; simp; linarith)
  have high := (regular F S B X hom inside two (fun _ h ↦ h)).union (irreducible F S B X hom inside two (fun _ h ↦ h))
  norm_num only [Nat.cast_ofNat,show (12:ℝ)-2=10 by norm_num] at high
  have cover := limited.union high
  rw [←add_mul,←add_mul] at cover
  apply cover.subset
  rintro x ⟨hx,notBad⟩
  by_cases few : finrank K (quotientFibreSpan S X x)≤5
  · exact Or.inl ⟨hx,few⟩
  by_cases reg : x∈regularPolarClassPoints F S X
  · exact Or.inr (Or.inl reg)
  by_cases irr : x∈irreduciblePolarClassPoints F S X
  · exact Or.inr (Or.inr irr)
  apply False.elim (notBad ⟨hx,Nat.lt_of_not_ge few,?_,irr⟩)
  intro h hh
  by_contra! high
  exact reg ⟨hx,h,hh,high⟩

/-- An original-box estimate on just the six-or-more-dimensional low-polar
classes suffices for the entire twelve-coordinate middle-height family.
The tested space has height at most `D*B^(23/25)` and all heights here
are relative to the given fixed number field. -/
theorem fiveSingleLineFinite_twelve_of_remainingBoxes (K : Type) [Field K] [NumberField K]
    (P : Poly K 12 → Prop) (full : ∀ {F},geoForm 3 F → P F → effective F=9)
    (remaining : ∀ D≥(1:ℝ), ∃ M≥(1:ℝ), ∀ ε>(0:ℝ), ∃ C>(0:ℝ),
      ∀ (F : Poly K 12) (S : Submodule K (Vec K 12)) (B : ℝ), geoForm 3 F → singularCodim F 3 → P F →
        2≤B → coeffHeight F≤B^(19/25:ℝ) → shortFree F (M*B) → finrank K S+4=12 →
        (S:Set _)⊆singularCone F → planeHeight S≤D*B^(23/25:ℝ) →
        CardBound (fiveSingleLineFinite_remainingPoints F S B) (C*B^(10+ε))) :
    fiveSingleLineMiddleCount K 12 P 4 := by
  apply (fiveSingleLineFinite_twelve_iff_smallSingularSpaces K P full).mpr
  intro D unit
  let I := LinearEquiv.refl K (Vec K 12)
  obtain ⟨R,runit,project⟩ := projectiveBoxInCoordinates I
  obtain ⟨M,hm,residual⟩ := remaining D unit
  have rp := zero_lt_one.trans_le runit
  refine ⟨M*R,one_le_mul_of_one_le_of_one_le hm runit,fun ε ep ↦ ?_⟩
  obtain ⟨c,cp,good⟩ := fiveSingleLineFinite_countedClasses K D ε unit ep
  obtain ⟨a,ap,bad⟩ := residual ε ep
  refine ⟨(c+a)*R^(10+ε),mul_pos (add_pos cp ap) (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨cod,⟨model,S,dim,sing,ht⟩,_,cap,free⟩
  have bp : 0<B := by linarith
  have grow : B≤R*B := le_mul_of_one_le_left bp.le runit
  have pos := bp.trans_le grow
  have one : 1≤R*B := by linarith
  have upper := cap.le.trans (Real.rpow_le_rpow bp.le grow (by norm_num : 0≤(19/25:ℝ)))
  have bound : planeHeight S≤D*(R*B)^(23/25:ℝ) := ht.trans (mul_le_mul_of_nonneg_left (by
    calc (coeffHeight F)^(23/19:ℝ) ≤ ((R*B)^(19/25:ℝ))^(23/19:ℝ) :=
           Real.rpow_le_rpow (Height.mulHeight_pos _).le upper (by norm_num)
         _ = _ := by rw [←Real.rpow_mul pos.le];norm_num) (zero_le_one.trans unit))
  have goodCount := good F S (R*B) geo.1 sing dim (two.trans grow) (bound.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le one (show (23/25:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)) (zero_le_one.trans unit)))
  have badCount := bad F S (R*B) geo cod model (two.trans grow) upper (by simpa only [←mul_assoc] using free) dim sing bound
  have combined := goodCount.union badCount
  have all := combined.subset (S:=zeroBox F (R*B)) (fun x hx ↦
    (em (x∈fiveSingleLineFinite_remainingPoints F S (R*B))).elim Or.inr (fun outside ↦ Or.inl ⟨hx,outside⟩))
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (all.2.trans_eq ?_)⟩
  rw [←add_mul,Real.mul_rpow rp.le bp.le,←mul_assoc]
  norm_num

end DimensionGrowth
