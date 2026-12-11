/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.WeakCubicPointCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSpaceWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The arithmetic summation for smooth witnesses in the sevenfold count with large Gauss image.
Only spaces in the specified family enter the per-point incidence bound. A witness may belong to
the complement of the open met by its space. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- The required fibre estimate for a fixed smooth original point and
Plücker heights up to the cutoff used for the flags. -/
def sevenfoldSmoothFibreBound (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (R g : ℝ) : Prop :=
  ∀ p ∈ hypersurface F, p.rep ∉ singularCone F → ∀ D ≥ (1:ℝ), D ≤ R →
    CardBound {W ∈ S | p.rep ∈ W ∧ planeHeight W ≤ D} (g*D^(4+1/200:ℝ))

def sevenfoldMarkedSpaces (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (L R : ℝ) :=
  {W ∈ S | planeHeight W ≤ R ∧ ∃ p ∈ hypersurface F, p.rep ∈ W ∧ p.rep ∉ singularCone F ∧
    p.mulHeight ≤ L*(planeHeight W)^(1/4:ℝ)}

private theorem sevenfoldWitness_heightBound
    (K : Type) [Field K] [NumberField K] :
    ∃ c > (0:ℝ), ∀ (F : Poly K 9), geoForm 3 F → ∀ T ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) T) (c*T^(43/6+1/200:ℝ)) := by
  simpa only [Nat.cast_ofNat,show (9-2+1/6:ℝ) = 43/6 by norm_num] using
    weakProjectiveCubic_count K 9 (by decide) (1/200) (by norm_num)

/-- From the point-fibre bound to a quadratic height count at a fixed
upper cutoff R. The factor R^(19/5) retains the summable Plücker weight. -/
theorem sevenfoldMarkedSpaces_count_proved
    (K : Type) [Field K] [NumberField K] {L : ℝ} (hL : 1 ≤ L) :
    ∃ c > (0:ℝ), ∀ (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (R g : ℝ),
      geoForm 3 F → 1 ≤ R → 0 < g → sevenfoldSmoothFibreBound F S R g → ∀ H ≥ (1:ℝ),
      CardBound {W ∈ sevenfoldMarkedSpaces F S L R | planeHeight W ≤ H} (c*g*R^(19/5:ℝ)*H^2) := by
  let s := (43/6+1/200:ℝ)
  obtain ⟨a,ha,witness⟩ := sevenfoldWitness_heightBound K
  have posL := zero_lt_one.trans_le hL
  refine ⟨a*(2*L)^s,by positivity,?_⟩
  intro F S R g geo hR hg fibres H hH
  let D := min R H
  have hD : 1 ≤ D := le_min hR hH
  have pd := zero_lt_one.trans_le hD
  let T := (2*L)*D^(1/4:ℝ)
  have two : 2 ≤ T := by
    have u := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hD (by norm_num : 0 ≤ (1/4:ℝ)))
    dsimp only [T]; linarith
  let I := atHeight {p ∈ hypersurface F | p.rep ∉ singularCone F} T
  have indices : CardBound I (a*T^s) := (witness F geo T two).subset (fun _ h ↦ ⟨h.1.1,h.2⟩)
  let part (p : I) := {W ∈ S | p.val.rep ∈ W ∧ planeHeight W ≤ D}
  have each (p : I) : CardBound (part p) (g*D^(4+1/200:ℝ)) :=
    fibres p.val p.property.1.1 p.property.1.2 D hD (min_le_left ..)
  apply (cardBound_of_set_cover indices _ part ?_ (by positivity) each).weaken
  · calc
      _ = (a*(2*L)^s*g)*D^((1/4)*s+(4+1/200)) := by
        rw [show T = _ from rfl,Real.mul_rpow (by positivity : 0 ≤ 2*L) (Real.rpow_nonneg pd.le _),
          ← Real.rpow_mul pd.le,Real.rpow_add pd ((1/4)*s) (4+1/200)]; ring
      _ ≤ (a*(2*L)^s*g)*D^(19/5+2:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD (by norm_num [s])) (by positivity)
      _ ≤ _ := by rw [Real.rpow_add pd,Real.rpow_two,mul_assoc (a*(2*L)^s*g)]
                  gcongr
                  · exact min_le_left ..
                  · exact min_le_right ..
  · rintro W ⟨⟨member,small,p,onF,inW,smooth,ht⟩,cut⟩
    have leD : planeHeight W ≤ D := le_min small cut
    have ht' : p.mulHeight ≤ T := ht.trans (mul_le_mul (by linarith : L ≤ 2*L)
      (Real.rpow_le_rpow (Height.mulHeight_pos _).le leD (by norm_num)) (Real.rpow_nonneg (Height.mulHeight_pos _).le _)
      (by positivity))
    exact ⟨⟨p,⟨onF,smooth⟩,ht'⟩,member,inW,leD⟩

theorem sevenfoldMarkedSpaces_count (_pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] {L : ℝ} (hL : 1 ≤ L) :
    ∃ c > (0:ℝ), ∀ (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (R g : ℝ),
      geoForm 3 F → 1 ≤ R → 0 < g → sevenfoldSmoothFibreBound F S R g → ∀ H ≥ (1:ℝ),
      CardBound {W ∈ sevenfoldMarkedSpaces F S L R | planeHeight W ≤ H} (c*g*R^(19/5:ℝ)*H^2) :=
  sevenfoldMarkedSpaces_count_proved K hL

/-- After the smooth point-fibre estimate, all marked three-spaces of
height at most A B^(5/8) together cost O(B^7) in original point height. -/
theorem sevenfoldSmoothSpacePoints_proved
    (K : Type) [Field K] [NumberField K] {A L : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) :
    ∃ c > (0:ℝ), ∀ (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (B g : ℝ),
      geoForm 3 F → 2 ≤ B → 0 < g → (∀ W ∈ S, finrank K W = 4) →
      let R := A*B^(5/8:ℝ)
      sevenfoldSmoothFibreBound F S R g →
      CardBound (atHeight {q : Point K 9 | ∃ W ∈ sevenfoldMarkedSpaces F S L R, q.rep ∈ W} B) (c*g*B^7) := by
  obtain ⟨a,ha,spaces⟩ := sevenfoldMarkedSpaces_count_proved K hL
  obtain ⟨v,hv,sum⟩ := shortLinearSpaces_heightSum K 9 3
  refine ⟨v*a*(A+1)*A^(24/5:ℝ),by positivity,?_⟩
  intro F S B g geo hB hg ranks R fibres
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit (by norm_num))
  have pr := zero_lt_one.trans_le hR
  have small : R ≤ A*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (5/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one B)) (zero_le_one.trans hA)
  let M := sevenfoldMarkedSpaces F S L R
  have mass := sum M (a*g*R^(19/5:ℝ)) (by positivity) (fun W h ↦ ranks W h.1)
    (spaces F S R g geo hR hg fibres) B unit R hR
  have powers : R^(19/5:ℝ)*R = A^(24/5:ℝ)*B^3 := calc
    _ = R^(24/5:ℝ) := by rw [show (24/5:ℝ) = 19/5+1 by norm_num,Real.rpow_add pr,Real.rpow_one]
    _ = _ := by dsimp only [R]; rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _),
        ← Real.rpow_mul pb.le,show (5/8:ℝ)*(24/5) = 3 by norm_num,Real.rpow_ofNat]
  have side : B^3*R^2 + B^4*R ≤ (A+1)*B^4*R := calc
    _ = (B^3*R)*R + B^4*R := by ring
    _ ≤ (B^3*(A*B))*R+B^4*R := by gcongr
    _ = _ := by ring
  apply (mass.subset (fun _ h ↦ by obtain ⟨⟨W,mem,inside⟩,ht⟩ := h; exact ⟨⟨W,mem,mem.2.1,inside⟩,ht⟩)).weaken
  calc
    _ ≤ v*(a*g*R^(19/5:ℝ))*((A+1)*B^4*R) := mul_le_mul_of_nonneg_left side (by positivity)
    _ = (v*a*(A+1)*g*B^4)*(R^(19/5:ℝ)*R) := by ring
    _ = _ := by rw [powers]; ring

theorem sevenfoldSmoothSpacePoints (_pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] {A L : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) :
    ∃ c > (0:ℝ), ∀ (F : Poly K 9) (S : Set (Submodule K (Vec K 9))) (B g : ℝ),
      geoForm 3 F → 2 ≤ B → 0 < g → (∀ W ∈ S, finrank K W = 4) →
      let R := A*B^(5/8:ℝ)
      sevenfoldSmoothFibreBound F S R g →
      CardBound (atHeight {q : Point K 9 | ∃ W ∈ sevenfoldMarkedSpaces F S L R, q.rep ∈ W} B) (c*g*B^7) :=
  sevenfoldSmoothSpacePoints_proved K hA hL

/-- Remaining geometric input for the sevenfold count with large Gauss image. The chosen family
can depend on the cubic and on B. Both constants must be uniform in these choices. -/
def sevenfoldSpaceGeometry (K : Type) [Field K] [NumberField K] (ε L : ℝ) : Prop :=
  ∃ M A g c : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < g ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ),
    geoForm 3 F → 2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
    (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
    let R := A*B^(5/8:ℝ)
    ∃ S : Set (Submodule K (Vec K 9)), (∀ W ∈ S, finrank K W = 4 ∧ ∀ y ∈ W, eval y F = 0) ∧
      sevenfoldSmoothFibreBound F S R g ∧
      CardBound {q ∈ sevenfoldSmoothResidual F B R L | ¬∃ W ∈ S, q.rep ∈ W ∧ planeHeight W ≤ R} (c*B^(7+ε))

theorem sevenfoldSmoothResidual_of_spaceGeometry
    (K : Type) [Field K] [NumberField K] {ε L : ℝ} (hε : 0 < ε) (hL : 1 ≤ L)
    (geometry : sevenfoldSpaceGeometry K ε L) :
    ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
      2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
      (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
      CardBound (sevenfoldSmoothResidual F B (A*B^(5/8:ℝ)) L) (C*B^(7+ε)) := by
  obtain ⟨M,A,g,c,hM,hA,hg,hc,get⟩ := geometry
  obtain ⟨v,hv,points⟩ := sevenfoldSmoothSpacePoints_proved K hA hL
  refine ⟨M,A,c+v*g,hM,hA,by positivity,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨S,spaces,fibres,bad⟩ := get F B geo hB normal rank free scope
  have good := (points F S B g geo hB hg (fun W h ↦ (spaces W h).1) fibres).weaken
    (show v*g*B^7 ≤ v*g*B^(7+ε) by
      rw [← Real.rpow_ofNat B 7]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_add_of_nonneg_right hε.le)) (by positivity))
  rw [add_mul]
  apply (bad.union good).subset
  intro q hq
  by_cases hit : ∃ W ∈ S, q.rep ∈ W ∧ planeHeight W ≤ A*B^(5/8:ℝ)
  · obtain ⟨W,mem,inside,cap⟩ := hit
    obtain ⟨rk,van⟩ := spaces W mem
    obtain ⟨p,through,smooth,ht⟩ := hq.2.2.2 W inside cap rk van
    exact Or.inr ⟨⟨W,⟨mem,cap,p,van _ through,through,smooth,ht⟩,inside⟩,hq.1.2⟩
  · exact Or.inl ⟨hq,hit⟩

theorem sevenfoldSmoothResidual_of_geometry (_pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] {ε L : ℝ} (hε : 0 < ε) (hL : 1 ≤ L)
    (geometry : sevenfoldSpaceGeometry K ε L) :
    ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
      2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
      (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
      CardBound (sevenfoldSmoothResidual F B (A*B^(5/8:ℝ)) L) (C*B^(7+ε)) :=
  sevenfoldSmoothResidual_of_spaceGeometry K hε hL geometry

end DimensionGrowth
