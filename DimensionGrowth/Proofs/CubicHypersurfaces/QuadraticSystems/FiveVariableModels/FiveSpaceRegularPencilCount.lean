/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import Mathlib.Algebra.MvPolynomial.Funext

/-! The height-small radical with two essential directions when the
original pencil contains a quadric of rank at least three. Singular
directions are removed from the cubic before summing actual differences. -/

public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth

/-- The exceptional members of a regular pencil cut the original cubic
properly. On the complement every actual polar has the required
quotient count. All constants are independent of the pencil. -/
theorem fiveSpaceSmallRadical_regularPencilCount (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ η : ℝ)
    (one : 1 ≤ A₀) (positive : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)) (B : ℝ), geoForm 3 F →
      2 ≤ B → shortFree F B → finrank K A+6=n → planeHeight A ≤ A₀*B^2 →
      (A : Set _) ⊆ singularCone F → directionalRank F A=2 → (∃ h ∈ A, 3 ≤ effective (polar F h)) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨g,hg,cut⟩ := cubicQuadric_zeroBox K n
  obtain ⟨u,hu,images⟩ := smallRadical_integralPolarImage K n η positive
  obtain ⟨c,hc,sum⟩ := fiveSpaceSmallRadicalPair_of_polarImages lattice K n hn A₀ u η one hu positive
  refine ⟨4*g+c,by positivity,?_⟩
  intro F A B cubic large free dim ht sing rank high
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  obtain ⟨E,card,good,classes⟩ := smallRadical_exceptionalQuadrics cubic.1 A rank high
  let bad := {x ∈ zeroBox F B | ∃ e ∈ E, eval x e=0}
  let S := {x ∈ zeroBox F B | ∀ e ∈ E, eval x e ≠ 0}
  let U := integralBoxSpan A ((2:ℝ)^finrank ℚ K*B)
  have badCount : CardBound bad (4*(g*B^((n:ℝ)-2))) := by
    apply cardBound_of_set_cover (I:=(E:Set (Poly K n))) (a:=4)
      ⟨E.finite_toSet,by rw [Set.ncard_coe_finset]; exact_mod_cast card⟩
      bad (fun e ↦ {x ∈ zeroBox F B | eval x e.val=0})
    · rintro x ⟨hx,e,he,zero⟩
      exact ⟨⟨e,he⟩,hx,zero⟩
    · positivity
    · intro e
      exact cut F e.val B cubic (good _ e.property).1 (good _ e.property).2 unit
  have rest : CardBound S (c*B^((n:ℝ)-2+η)) := by
    apply sum F A B S cubic.1 unit free dim ht sing (fun _ hx ↦ hx.1)
    intro h hh _hbox nvert
    rcases classes h hh nvert with highRank | ⟨e,he,a,na,eq⟩
    · exact images F A U B S h cubic.1 sing (integralBoxSpan_le ..) hh
        (quadratic_geoForm_of_threeEffective (cubicPolar_homogeneous cubic.1 h) highRank)
        large (fun _ hx ↦ hx.1.1)
    · have empty : {x ∈ S | eval x (polar F h)=0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        rintro x ⟨hx,van⟩
        rw [eq,smul_eq_C_mul,map_mul,eval_C] at van
        exact hx.2 e he ((mul_eq_zero.mp van).resolve_left na))
      rw [empty,Set.image_empty]
      exact ⟨Set.finite_empty,by
        rw [Set.ncard_empty,Nat.cast_zero]
        exact mul_nonneg (mul_nonneg hu.le (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)⟩
  have total := (badCount.union rest).subset (S:=zeroBox F B) (by
    intro x hx
    by_cases van : ∃ e ∈ E, eval x e=0
    · exact Or.inl ⟨hx,van⟩
    · exact Or.inr ⟨hx,fun e he z ↦ van ⟨e,he,z⟩⟩)
  apply total.weaken
  have compare := Real.rpow_le_rpow_of_exponent_le unit (show (n:ℝ)-2 ≤ n-2+η by linarith)
  calc
    _ ≤ 4*(g*B^((n:ℝ)-2+η))+c*B^((n:ℝ)-2+η) := by gcongr
    _ = _ := by ring

/-- Applied to the original descended flag, the polar space has
dimension two automatically. The fixed dilation accounts for balanced
integral representatives of all projective points. -/
theorem fiveSpaceSmallRadical_regularFlag (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ shortFree F (M*B) ∧
      ∃ (A : Submodule K (Vec K n)) (S H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) (baseSpace A) S H R ∧ finrank (Alg K) S+3=n ∧
        finrank K A+6=n ∧ planeHeight A ≤ A₀*B^2 ∧ ∃ h ∈ A, 3 ≤ effective (polar F h)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  have mp := zero_lt_one.trans_le hM
  refine ⟨M,hM,?_⟩
  intro η pos
  obtain ⟨c,hc,count⟩ := fiveSpaceSmallRadical_regularPencilCount lattice K n hn A₀ η one pos
  refine ⟨c*M^((n:ℝ)-2+η),by positivity,?_⟩
  rintro F cubic B large ⟨rank,cod,free,A,S,H,R,flag,sd,ad,ht,high⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : B ≤ M*B := le_mul_of_one_le_left bp.le hM
  obtain ⟨inside,sing⟩ := normalFlag_descendedRadical cubic.1 cod A flag sd
  have directions := smallRadical_polarRank F A inside
  have kernel : effective F + finrank K (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
    exact (vertex_kernel_rank F).2
  have result := count F A (M*B) cubic (large.trans scale) free ad
    (ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le scale 2) (zero_le_one.trans one)))
    sing (by omega) high
  have original : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F cubic.1 B bo
  rw [original] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (result.2.trans_eq ?_)⟩
  rw [Real.mul_rpow mp.le bp.le,mul_assoc]

end DimensionGrowth
