/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumOpenWitness
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSpaceParameters
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! The singleton-candidate branch of the short-section counts for cubic fivefolds and sixfolds
for a sixfold. A short witness may have several geometric parents; when one parent determines the
candidate uniquely the uniform six-parent fibre bound suffices. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def isolatedInCubicParent {K : Type} [Field K] (F : Poly K 8) (S : Set (Submodule K (Vec K 8)))
    (W : Submodule K (Vec K 8)) : Prop :=
  ∃ U : Submodule (Alg K) (Vec (Alg K) 8), finrank (Alg K) U = 5 ∧
    (∀ z ∈ U, eval z (geometric F) = 0) ∧ baseSpace W ≤ U ∧ ∀ V ∈ S, baseSpace V ≤ U → V = W

private theorem isolatedCandidate_fibre {K : Type} [Field K] (F : Poly K 8)
  (S : Set (Submodule K (Vec K 8)))
    (p : Point K 8)
    (fibres : CardBound (cubicCodimThreeThrough (geometric F)
      (extendVec (algebraMap K (Alg K)) p.rep)) 6) :
    CardBound {W ∈ S | isolatedInCubicParent F S W ∧ p.rep ∈ W} 6 := by
  classical
  let parents := cubicCodimThreeThrough (geometric F) (extendVec (algebraMap K (Alg K)) p.rep)
  let piece (U : parents) := {W ∈ S | baseSpace W ≤ U.val ∧ ∀ V ∈ S, baseSpace V ≤ U.val → V = W}
  have each (U : parents) : CardBound (piece U) 1 := by
    have single : (piece U).Subsingleton := fun W hw V hv ↦ (hw.2.2 V hv.1 hv.2.1).symm
    exact ⟨single.finite,by exact_mod_cast (Set.ncard_le_one single.finite).mpr single⟩
  apply (cardBound_of_set_cover fibres _ piece ?_ (by norm_num) each).weaken (by norm_num)
  rintro W ⟨member,⟨U,rk,van,inside,only⟩,through⟩
  exact ⟨⟨U,rk,inside (Submodule.subset_span ⟨_,through,rfl⟩),van⟩,member,inside,only⟩

/-- The only higher-dimensional point estimate used for the space witnesses
in dimension six. The constant is chosen before the original cubic. -/
@[expose] def SixfoldWeakPointBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ε : ℝ}, 0 < ε →
    ∃ C > (0:ℝ), ∀ F : Poly K 8, geoForm 3 F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^(37/6+ε))

theorem sixfold_weakPointCount (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∀ (F : Poly K 8), geoForm 3 F → ∀ T ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) T) (c*T^(37/6+δ)) := by
  obtain ⟨a,κ,ha,_,count⟩ := pub K 7 (by decide)
  obtain ⟨b,hb,logs⟩ := logPower_height_bound κ hδ
  refine ⟨a*b,by positivity,?_⟩
  intro F geo T hT
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  have root : (12/7:ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have exponent : ((7:ℝ)-2+2/Real.sqrt 3) + δ ≤ 37/6+δ := by
    have le : 2/Real.sqrt 3 ≤ 7/6 := (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr (by linarith)
    linarith
  apply ((count F 3 T geo.1 geo.irreducible hT).2 rfl).weaken
  calc
    _ ≤ a*T^((7:ℝ)-2+2/Real.sqrt 3)*(b*T^δ) :=
      mul_le_mul_of_nonneg_left (logs _ hT) (by positivity)
    _ = a*b*T^(((7:ℝ)-2+2/Real.sqrt 3)+δ) :=
      by rw [Real.rpow_add pt ((7:ℝ)-2+2/Real.sqrt 3) δ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit exponent)
      (by positivity)

theorem sixfoldWeakPointBounds_of_published (pub : Claim.publishedCounting)
  : SixfoldWeakPointBounds :=
  fun K _ _ _ hε ↦ sixfold_weakPointCount pub K hε

/-- At scale D the spaces with a determining parent and fourth minimum
at most D^(2/3) number O(D^(13/3)). Uniform in the family S and in
the geometric exceptional equation of degree at most M. -/
theorem sixfold_isolatedSmallMinimum_of_points (pointBounds : SixfoldWeakPointBounds)
    (K : Type) [Field K] [NumberField K] (M : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 8) (G : Poly (Alg K) 8) (r : ℕ), geoForm 3 F →
      G.IsHomogeneous r → 0 < r → r ≤ M →
      (∀ x, eval x (geometric F) = 0 → eval x G ≠ 0 →
        (cubicCodimThreeThrough (geometric F) x).Finite ∧
          (cubicCodimThreeThrough (geometric F) x).ncard ≤ 6) →
      ∀ (S : Set (Submodule K (Vec K 8))),
      (∀ W ∈ S, finrank K W = 4 ∧ (∀ x ∈ W, eval x F = 0) ∧
        ∃ x ∈ W, eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0) →
      ∀ D ≥ (1:ℝ), CardBound {W ∈ S | isolatedInCubicParent F S W ∧ relMinimum W 4 ≤ D^(2/3:ℝ)}
          (C*D^(13/3:ℝ)) := by
  obtain ⟨a,ha,witness⟩ := minimumFrame_openWitness K 8 4 M (by decide)
  obtain ⟨b,hb,points⟩ := pointBounds K (show 0 < (1/3:ℝ) by norm_num)
  rw [show (37/6+1/3:ℝ) = 13/2 by norm_num] at points
  let c := 2*a
  have two : 2 ≤ c := by dsimp [c]; linarith
  have pc : 0 < c := by linarith
  refine ⟨b*c^(13/2:ℝ)*6,by positivity,?_⟩
  intro F G r geo hom hr deg fibres S props D hD
  let ι := algebraMap K (Alg K)
  let T := c*D^(2/3:ℝ)
  have unit : 1 ≤ D^(2/3:ℝ) := Real.one_le_rpow hD (by norm_num)
  have ht : 2 ≤ T := two.trans (le_mul_of_one_le_right pc.le unit)
  let pts := {p ∈ atHeight (hypersurface F) T | eval (extendVec ι p.rep) G ≠ 0}
  have size : CardBound pts (b*T^(13/2:ℝ)) := (points F geo T ht).subset fun _ h ↦ h.1
  let through (p : pts) := {W ∈ S | isolatedInCubicParent F S W ∧ p.val.rep ∈ W}
  have each (p : pts) : CardBound (through p) 6 := by
    let x := extendVec ι p.val.rep
    have onF : eval x (geometric F) = 0 := (MvPolynomial.map_eval ι p.val.rep F).symm.trans
      ((congrArg ι (show eval p.val.rep F = 0 from p.property.1.1)).trans (map_zero ι))
    obtain ⟨fin,cap⟩ := fibres x onF p.property.2
    exact isolatedCandidate_fibre F S p.val ⟨fin,by exact_mod_cast cap⟩
  have budget : b*T^(13/2:ℝ)*6 = b*c^(13/2:ℝ)*6*D^(13/3:ℝ) := by
    dsimp only [T]
    rw [Real.mul_rpow pc.le (Real.rpow_nonneg (zero_le_one.trans hD) _),← Real.rpow_mul
      (zero_le_one.trans hD),
      show (2/3:ℝ)*(13/2) = 13/3 by norm_num]; ring
  apply (cardBound_of_set_cover size _ through ?_ (by norm_num) each).weaken budget.le
  rintro W ⟨member,only,small⟩
  obtain ⟨rk,van,meets⟩ := props W member
  obtain ⟨p,hp,good,low⟩ := witness W rk G r hom hr deg meets
  have bound : p.mulHeight ≤ T := low.trans (mul_le_mul (by dsimp [c]; linarith : a ≤ c) small
    (zero_le_one.trans (relMinimum_one_le W (by decide) rk.ge)) pc.le)
  exact ⟨⟨p,⟨van _ hp,bound⟩,good⟩,member,only,hp⟩

theorem sixfold_isolatedSmallMinimum (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (M : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 8) (G : Poly (Alg K) 8) (r : ℕ), geoForm 3 F →
      G.IsHomogeneous r → 0 < r → r ≤ M →
      (∀ x, eval x (geometric F) = 0 → eval x G ≠ 0 →
        (cubicCodimThreeThrough (geometric F) x).Finite ∧
          (cubicCodimThreeThrough (geometric F) x).ncard ≤ 6) →
      ∀ (S : Set (Submodule K (Vec K 8))),
      (∀ W ∈ S, finrank K W = 4 ∧ (∀ x ∈ W, eval x F = 0) ∧
        ∃ x ∈ W, eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0) →
      ∀ D ≥ (1:ℝ), CardBound {W ∈ S | isolatedInCubicParent F S W ∧ relMinimum W 4 ≤ D^(2/3:ℝ)}
          (C*D^(13/3:ℝ)) :=
  sixfold_isolatedSmallMinimum_of_points (sixfoldWeakPointBounds_of_published pub) K M

end DimensionGrowth
