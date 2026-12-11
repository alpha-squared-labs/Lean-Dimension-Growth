/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionHigherCurves
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankThreeConic
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection

/-! The conic cost in the short-section counts for cubic fivefolds and sixfolds is summed together
with the square of the actual auxiliary degree u. A split at Chow height 2 T^(6/7) gives the
additional term T^(11/7) in every proper cut of a nonruled cubic surface. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem sectionConics_squareBudget (conics : Claim.residualConics) (K : Type) [Field K] [NumberField K]
    {η : ℝ} (hη : 0 < η) : ∃ C > (0:ℝ), ∀ (F : Poly K 4), geoForm 3 F → ¬ruled (geometric F) →
      ∀ (T : ℝ), 2 ≤ T → ∀ (u : ℕ) (S : Set (Set (Vec (Alg K) 4))), CardBound S (3*u) →
      (∀ V ∈ S, smoothConic (K := K) V ∧ (∀ x ∈ V, eval x (geometric F) = 0) ∧
        ∃ Ψ : Poly K 6, chowConic V Ψ) →
      CardBound (atHeight {p : Point K 4 | ∃ V ∈ S, p ∈ descPoints V} T)
        (C*T^η*((u:ℝ)^2+T^(11/7:ℝ))) := by
  classical
  let θ := η/2
  have hθ := half_pos hη
  obtain ⟨a,ha,point,count⟩ := conics K θ hθ
  let c := 2*a*a*2^(2/3+θ)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c+6*a,by positivity,?_⟩
  intro F hf nonruled T hT u S size members
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  let R := 2*T^(6/7:ℝ)
  have hR : 2 ≤ R := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow unit (by norm_num))
  let low := {V ∈ S | ∃ Ψ : Poly K 6, chowConic V Ψ ∧ coeffHeight Ψ ≤ R}
  let pts (V : Set (Set (Vec (Alg K) 4))) := atHeight {p : Point K 4 | ∃ W ∈ V, p ∈ descPoints W} T
  let budget := (u:ℝ)^2+T^(11/7:ℝ)
  have pb : 0 ≤ budget := by dsimp only [budget]; positivity
  have top : T^(11/7:ℝ) ≤ budget := le_add_of_nonneg_left (sq_nonneg _)
  have lowN := (count F hf nonruled R hR).subset (show low ⊆ _ from
    fun V h ↦ ⟨(members V h.1).1,(members V h.1).2.1,h.2⟩)
  have lowPts : CardBound (pts low) (c*T^η*budget) := by
    have each (V : low) : CardBound (atHeight (descPoints (K := K) V.val) T) (2*a*T^(1+θ)) := by
      obtain ⟨Ψ,chow,_⟩ := V.property.2
      have saving := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ coeffHeight Ψ from Height.one_le_mulHeight _)
        (by norm_num : (-1/4:ℝ) ≤ 0)
      apply (point _ Ψ (members _ V.property.1).1 chow T hT).weaken
      calc
        _ ≤ a*T^θ*(2*T) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left saving pt.le]) (by positivity)
        _ = _ := by rw [Real.rpow_add pt,Real.rpow_one]; ring
    apply (cardBound_of_set_cover lowN (pts low) (fun V ↦ atHeight (descPoints (K := K) V.val) T)
      (by rintro p ⟨⟨V,hV,onV⟩,height⟩; exact ⟨⟨V,hV⟩,onV,height⟩) (by positivity) each).weaken
    calc
      _ = c*T^((6/7)*(2/3+θ)+(1+θ)) := by
        dsimp only [R,c]; rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg pt.le _),
          ← Real.rpow_mul pt.le,Real.rpow_add pt ((6/7)*(2/3+θ))]; ring
      _ ≤ c*T^(η+11/7) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
        (by dsimp only [θ]; linarith)) hc.le
      _ ≤ _ := by rw [Real.rpow_add pt η]; rw [← mul_assoc]; gcongr
  let high := S \ low
  have highPts : CardBound (pts high) ((6*a)*T^η*budget) := by
    have each (V : high) : CardBound (atHeight (descPoints (K := K) V.val) T) (2*a*T^θ*T^(11/14:ℝ)) := by
      obtain ⟨smooth,_,Ψ,chow⟩ := members _ V.property.1
      have big : R ≤ coeffHeight Ψ := le_of_not_ge fun small ↦ V.property.2 ⟨V.property.1,Ψ,chow,small⟩
      have ht : T^(6/7:ℝ) ≤ R := le_mul_of_one_le_left (Real.rpow_nonneg pt.le _) (by norm_num)
      have saving : T*coeffHeight Ψ^(-1/4:ℝ) ≤ T^(11/14:ℝ) := calc
        _ ≤ T*(T^(6/7:ℝ))^(-1/4:ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos pt _) (ht.trans big) (by norm_num)) pt.le
        _ = _ := by
          rw [← Real.rpow_mul pt.le]
          nth_rw 1 [← Real.rpow_one T]
          rw [← Real.rpow_add pt]; norm_num
      apply (point _ Ψ smooth chow T hT).weaken
      calc
        _ ≤ a*T^θ*(2*T^(11/14:ℝ)) := mul_le_mul_of_nonneg_left
          (by linarith [Real.one_le_rpow unit (by norm_num : (0:ℝ) ≤ 11/14)]) (by positivity)
        _ = _ := by ring
    apply (cardBound_of_set_cover (size.subset (show S \ low ⊆ S from fun _ h ↦ h.1)) (pts (S \ low))
      (fun V ↦ atHeight (descPoints (K := K) V.val) T)
      (by rintro p ⟨⟨V,hV,onV⟩,height⟩; exact ⟨⟨V,hV⟩,onV,height⟩) (by positivity) each).weaken
    have sq : (T^(11/14:ℝ))^2 = T^(11/7:ℝ) := by rw [← Real.rpow_mul_natCast pt.le]; norm_num
    have mixed : (u:ℝ)*T^(11/14:ℝ) ≤ budget := by
      dsimp only [budget]; rw [← sq]; nlinarith [sq_nonneg ((u:ℝ)-T^(11/14:ℝ)),sq_nonneg (u:ℝ),sq_nonneg (T^(11/14:ℝ))]
    calc
      _ = (6*a)*T^θ*((u:ℝ)*T^(11/14:ℝ)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by dsimp only [θ]; linarith))
        (by positivity)) mixed (by positivity) (by positivity)
  refine ((lowPts.union highPts).subset ?_).weaken (by dsimp only [budget]; ring_nf; exact le_rfl)
  rintro p ⟨⟨V,hV,onV⟩,height⟩
  by_cases mem : V ∈ low
  · exact Or.inl ⟨⟨V,mem,onV⟩,height⟩
  · exact Or.inr ⟨⟨V,⟨hV,mem⟩,onV⟩,height⟩

/-- Count the actual intersection of the cubic with an auxiliary form
off its rational surface lines. This needs no coverage assumption on G. -/
theorem cubicCut_offLines_of_curves (curveBounds : ProjectiveCurvePointBounds) (conics : Claim.residualConics)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F G : Poly K 4) (u : ℕ), geoForm 3 F → ¬ruled (geometric F) →
      G.IsHomogeneous u → ¬ F ∣ G → ∀ T > (0:ℝ),
      CardBound (atHeight ((hypersurface F ∩ hypersurface G) ∩ offSurfaceLines F) T)
        (C*T^η*((u:ℝ)^2+T^(11/7:ℝ))) := by
  classical
  obtain ⟨c,hc,conicPts⟩ := sectionConics_squareBudget conics K hη
  obtain ⟨g,hg,higher⟩ := cubicCut_higherDegreePoints_of_curves curveBounds K hη
  let h := 18+c+g
  have ph : 0 < h := by dsimp only [h]; positivity
  refine ⟨h*2^η*2^(11/7:ℝ),by positivity,?_⟩
  intro F G u hf nonruled hom proper T pt
  let Z := (hypersurface F ∩ hypersurface G) ∩ offSurfaceLines F
  have large (X : ℝ) (hX : 2 ≤ X) : CardBound (atHeight Z X) (h*X^η*((u:ℝ)^2+X^(11/7:ℝ))) := by
    have unit : 1 ≤ X := by linarith
    have px := zero_lt_one.trans_le unit
    obtain ⟨r,I,δ,budget,prime,pos,degree,inside,covers⟩ := cubicSection_curveFamily hf hom proper
    obtain ⟨Y,V,tiny,num,conic,low⟩ := surfaceCut_lowDegreeCover
      (cubicSurfaceConicGeometry_of_projection finiteProjection) hf I δ prime pos degree inside
    have num₀ : r ≤ ∑ i, δ i := calc
      _ = ∑ _i : Fin r, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ pos i)
    have size : (r:ℝ) ≤ 3*u := by exact_mod_cast (num₀.trans budget).trans_eq (Nat.mul_comm ..)
    let Q := (u:ℝ)^2+X^(11/7:ℝ)
    have hq : (u:ℝ) ≤ Q := by
      dsimp only [Q]; nlinarith [sq_nonneg ((u:ℝ)-1/2),Real.one_le_rpow unit (by norm_num : (0:ℝ) ≤ 11/7)]
    have few : CardBound Y (18*X^η*Q) := tiny.weaken (calc
      _ ≤ 18*(u:ℝ) := by linarith
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow unit hη.le)) hq (by positivity) (by positivity))
    have smooth := conicPts F hf nonruled X hX u V (num.weaken size) conic
    have high := higher X hX u r I δ budget prime degree
    have high' := high.weaken (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (4/3:ℝ) ≤ 11/7))) (by positivity))
    apply (((few.union smooth).union high').subset ?_).weaken (by dsimp only [h,Q]; ring_nf; exact le_rfl)
    rintro x ⟨⟨⟨onF,onG⟩,away⟩,height⟩
    obtain ⟨i,hi⟩ := covers x.rep x.rep_ne_zero onF onG
    by_cases big : 3 ≤ δ i
    · exact Or.inr ⟨⟨i,big,hi⟩,height⟩
    rcases low i (lt_of_not_ge big) ⟨hi,away⟩ with small | onV
    · exact Or.inl (Or.inl small)
    · exact Or.inl (Or.inr ⟨onV,height⟩)
  by_cases unit : 1 ≤ T
  · have bound := (large (2*T) (by linarith)).subset (show atHeight Z T ⊆ atHeight Z (2*T) from
      fun _ hx ↦ ⟨hx.1,hx.2.trans (by linarith)⟩)
    apply bound.weaken
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pt.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pt.le]
    have scale : 1 ≤ (2:ℝ)^(11/7:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    calc
      _ ≤ h*(2^η*T^η)*(2^(11/7:ℝ)*(u:ℝ)^2 + 2^(11/7:ℝ)*T^(11/7:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (sq_nonneg _) scale) le_rfl) (by positivity)
      _ = _ := by ring
  · have empty : atHeight Z T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ unit (x.one_le_mulHeight.trans hx.2)
    change CardBound (atHeight Z T) _
    rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩

theorem cubicCut_offLines (pub : Claim.publishedCounting) (conics : Claim.residualConics)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F G : Poly K 4) (u : ℕ), geoForm 3 F → ¬ruled (geometric F) →
      G.IsHomogeneous u → ¬ F ∣ G → ∀ T > (0:ℝ),
      CardBound (atHeight ((hypersurface F ∩ hypersurface G) ∩ offSurfaceLines F) T)
        (C*T^η*((u:ℝ)^2+T^(11/7:ℝ))) :=
  cubicCut_offLines_of_curves (projectiveCurvePointBounds_of_published pub) conics K hη

end DimensionGrowth
