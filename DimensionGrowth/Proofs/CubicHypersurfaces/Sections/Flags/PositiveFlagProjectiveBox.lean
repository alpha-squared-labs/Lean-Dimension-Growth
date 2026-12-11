/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPositiveOutputReduction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The positive-output family in the quadric-span count in effective rank at least ten, in the
original integral coordinates. The balanced equation and the specified flag work on the same box,
with all dilations chosen before the cubic. -/

public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

/-- Data at one fixed effective rank. Both heights refer to the hyperplane
on which the nonzero output is witnessed. -/
structure PositiveFlagBox {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (s : ℕ) (B A : ℝ) : Prop where
  geo : geoForm 3 (map (algebraMap (𝓞 K) K) Q)
  rank : effective (map (algebraMap (𝓞 K) K) Q)=s
  cod : singularCodim (map (algebraMap (𝓞 K) K) Q) 3
  coeff : largeCoefficients (map (algebraMap (𝓞 K) K) Q) (A*B^(19/25:ℝ))
  low : coeffHeight (map (algebraMap (𝓞 K) K) Q) ≤ B^(19/25:ℝ)
  positiveFlag : positiveBinaryFlag (geometric (map (algebraMap (𝓞 K) K) Q)) (baseSpace H)
  invariant : let g := map (algebraMap (𝓞 K) K) Q
              invariantSection g H (sectionVertexSpace g H)
  vertexDimension : n ≤ finrank K (sectionVertexSpace (map (algebraMap (𝓞 K) K) Q) H)+6
  heights : max (planeHeight H) (planeHeight (sectionVertexSpace (map (algebraMap (𝓞 K) K) Q) H)) ≤ A*B^A

/-- A large-box integral estimate for a coefficient-scaling invariant family
gives its projective estimate at every effective rank at least eight. -/
theorem positiveFlag_projective_of_integralFamily (flags : Claim.descendedQuadricFlag)
    (K : Type) [Field K] [NumberField K] (n s : ℕ) (hs : 8 ≤ s) (fit : s ≤ n)
    (P : Poly K n → Prop) (preserve : ∀ (u : Kˣ) (F : Poly K n),P F → P ((u:K) • F))
    (boxes : ∀ A ≥ (1:ℝ), ∃ R ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      2 ≤ B → ∀ (Q : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox Q H s B A →
        let g := map (algebraMap (𝓞 K) K) Q
        P g → shortFree g (R*B) → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+η))) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ P F ∧ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
        positiveBinaryFlag (geometric F) (baseSpace H)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,hm,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨c₀,h₀,normalize⟩ := positiveFlag_integralRepresentative_withScale K
  obtain ⟨h,a,ph,pa,flag⟩ := positiveFlag_prescribedHeight flags K n
  let A := max (max c₀ h) (max 1 a)
  have cA : c₀ ≤ A := (le_max_left ..).trans (le_max_left ..)
  have hA : h ≤ A := (le_max_right ..).trans (le_max_left ..)
  have aA : a ≤ A := (le_max_right ..).trans (le_max_right ..)
  have nonnegA := zero_le_one.trans (h₀.trans cA)
  obtain ⟨R,hR,est⟩ := boxes A (h₀.trans cA)
  refine ⟨R*m,one_le_mul_of_one_le_of_one_le hR hm,?_⟩
  intro η pos
  obtain ⟨c,cp,B₀,count⟩ := est η pos
  let e := (n:ℝ)-2+η
  let small := atHeight (Set.univ : Set (Point K n)) B₀
  let C := max (c*m^e) (small.ncard:ℝ)
  have mp := zero_lt_one.trans_le hm
  refine ⟨C,lt_of_lt_of_le (mul_pos cp (Real.rpow_pos_of_pos mp _)) (le_max_left ..),?_⟩
  rintro F geo B big ⟨member,rank,cod,span,low,free,H,_,positive⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have inc : B ≤ m*B := le_mul_of_one_le_left bp.le hm
  by_cases large : B₀ ≤ m*B
  · obtain ⟨inv,dim,heights⟩ := flag F H geo (rank ▸ (by omega : 8 ≤ s)) cod span positive
    obtain ⟨Q,u,model,hg,rg,cg,fg,vg,sg,zg,wg,tg⟩ := normalize n F H geo cod positive
    let g := map (algebraMap (𝓞 K) K) Q
    have low' := low.trans (Real.rpow_le_rpow bp.le inc (by norm_num : (0:ℝ) ≤ 19/25))
    have sublinear : B^(19/25:ℝ) ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ) ≤ 1)
    have cmp := low.trans (sublinear.trans inc)
    have nonnegHeight : 0 ≤ coeffHeight F := zero_le_one.trans (Height.one_le_mulHeight _)
    have height : h*coeffHeight F^a ≤ A*(m*B)^A :=
      mul_le_mul hA ((Real.rpow_le_rpow nonnegHeight cmp pa.le).trans
        (Real.rpow_le_rpow_of_exponent_le (bo.trans inc) aA)) (Real.rpow_nonneg nonnegHeight _) nonnegA
    have data : PositiveFlagBox Q H s (m*B) A := {
      geo := hg, rank := rg.trans rank, cod := cg, positiveFlag := fg
      coeff := fun d hd ↦ ⟨(wg d hd).1,fun v ↦ ((wg d hd).2 v).trans
        (mul_le_mul cA low' nonnegHeight nonnegA)⟩
      low := tg ▸ low'
      invariant := sectionVertex_invariant g H inv.1
      vertexDimension := vg ▸ dim
      heights := vg ▸ heights.trans height }
    have none := (sg (R*(m*B))).mpr (by rwa [←mul_assoc])
    have box := count (m*B) large (big.trans inc) Q H data (model.symm ▸ preserve u F member) none
    rw [zg] at box
    have proj := transfer F geo.1 B bo
    rw [show linearPullback idCoord.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at proj
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (box.2.trans ?_)⟩
    change c*(m*B)^e ≤ C*B^e
    rw [Real.mul_rpow mp.le bp.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)
  · have incl : atHeight (hypersurface F) B ⊆ small := fun x hx ↦
      ⟨Set.mem_univ x,hx.2.trans (inc.trans (le_of_not_ge large))⟩
    have ep : 0 ≤ e := by
      dsimp only [e]
      have : (8:ℝ) ≤ n := by exact_mod_cast hs.trans fit
      linarith
    exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard incl (atHeight_finite _ _))).trans
      ((le_max_right ..).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (le_max_right ..))
        (Real.one_le_rpow bo ep)))⟩

/-- A large-box integral estimate suffices at fixed rank. The transfer
absorbs all smaller heights by Northcott in the fixed ambient space. -/
theorem positiveFlag_projective_of_integral (flags : Claim.descendedQuadricFlag)
    (K : Type) [Field K] [NumberField K] (n s : ℕ) (hs : 10 ≤ s) (fit : s ≤ n)
    (boxes : ∀ A ≥ (1:ℝ), ∃ R ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      2 ≤ B → ∀ (Q : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox Q H s B A →
        let g := map (algebraMap (𝓞 K) K) Q
        shortFree g (R*B) → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+η))) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ H : Submodule K (Vec K n), (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
        positiveBinaryFlag (geometric F) (baseSpace H)) := by
  obtain ⟨M,hM,bound⟩ := positiveFlag_projective_of_integralFamily flags K n s (by omega) fit
    (fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun A one ↦ by
      obtain ⟨R,hR,est⟩ := boxes A one
      refine ⟨R,hR,?_⟩
      intro η pos
      obtain ⟨c,pc,B₀,count⟩ := est η pos
      exact ⟨c,pc,B₀,fun B high two Q H data _ free ↦ count B high two Q H data free⟩)
  exact ⟨M,hM,bound.monoFamily (fun _ _ _ h ↦ ⟨trivial,h⟩)⟩

end DimensionGrowth
