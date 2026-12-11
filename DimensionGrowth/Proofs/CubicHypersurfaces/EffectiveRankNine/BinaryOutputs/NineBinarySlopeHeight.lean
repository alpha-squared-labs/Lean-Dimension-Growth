/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryDoubleSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicConeDescent
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
public import DimensionGrowth.Statements.Cubics

/-! Rational points on a regular fixed-slope residual section. The
parametrization of the original hyperplane is arbitrary. A minimum
frame compares its rational points with the original projective height. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem elevenResidualCount (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),∀ (r : ℕ) (P : Poly K 11),
      r=2 ∨ r=3 → geoForm r P → ∀ B≥(2:ℝ),CardBound (atHeight (hypersurface P) B) (C*B^(19/2:ℝ)) := by
  obtain ⟨c,κ,pc,_,cubics⟩ := pub K 10 (by decide)
  obtain ⟨q,pq,quadrics⟩ := quad K 11 (1/2) (by norm_num)
  obtain ⟨L,pL,logs⟩ := logPower_height_bound κ (by norm_num : (0:ℝ)<1/4)
  refine ⟨max q (c*L),pq.trans_le (le_max_left ..),?_⟩
  rintro r P (rfl|rfl) g B big
  · have bound := quadrics P g B big
    norm_num at bound
    exact bound.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have bound := (cubics P 3 B g.1 g.irreducible big).2 rfl
    have one : 1≤B := by linarith
    have bp : 0<B := by linarith
    have root : (8/5:ℝ)≤Real.sqrt 3 := by
      have a := Real.sqrt_nonneg 3
      have b := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
      nlinarith
    have frac : 2/Real.sqrt 3≤5/4 := (div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<3))).mpr (by linarith)
    apply bound.weaken
    push_cast
    calc
      _ ≤ c*B^((10:ℝ)-2+2/Real.sqrt 3)*(L*B^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left (logs B big) (by positivity)
      _ = c*L*B^(((10:ℝ)-2+2/Real.sqrt 3)+1/4) := by rw [Real.rpow_add bp _ (1/4:ℝ)]; ring
      _ ≤ c*L*B^(19/2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (mul_nonneg pc.le pL.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- Original-height points on a residual equation given in an arbitrary
eleven-coordinate basis of its hyperplane. -/
def binarySlopeResidualPoints {K : Type} [Field K] {U : Submodule K (Vec K 12)}
    (b : Basis (Fin 11) K U) (P : Poly K 11) : Set (Point K 12) :=
  {p | ∃ h : p∈linearPoints U,eval (b.equivFun ⟨p.rep,h⟩) P=0}

/-- Every geometrically integral quadratic or cubic residual in a rational
hyperplane costs O_K(B^(19/2)) in the original twelve coordinates. The
constant is uniform in the parametrizing basis, hyperplane and equation. -/
theorem nineBinary_slopeResidualPointCount (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),∀ (U : Submodule K (Vec K 12))
      (b : Basis (Fin 11) K U) (r : ℕ) (P : Poly K 11),r=2 ∨ r=3 → geoForm r P → ∀ B≥(2:ℝ),
      CardBound (atHeight (binarySlopeResidualPoints b P) B) (C*B^(19/2:ℝ)) := by
  classical
  obtain ⟨a,pa,count⟩ := elevenResidualCount pub quad K
  obtain ⟨c,pc,frames⟩ := minimumFrame_coordinateHeight K 12 11 (by decide)
  let D := max 1 c
  have hd : 1≤D := le_max_left ..
  have dp := zero_lt_one.trans_le hd
  refine ⟨a*D^(19/2:ℝ),by positivity,?_⟩
  intro U b r P degrees g B big
  have rank : finrank K U=11 := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  obtain ⟨m,_,height⟩ := frames U rank
  let e := m.equivFun.symm.trans b.equivFun
  let R := linearPullback e.toLinearMap P
  have ge : geoForm r R := surjectiveQuotient_geoForm e.symm.toLinearMap e.symm.surjective g
    (G:=R) (fun x ↦ by simp [R,eval_linearPullback])
  have bp : 0<B := by linarith
  have bound := count r R degrees ge (D*B) (big.trans (le_mul_of_one_le_left bp.le hd))
  let S := atHeight (binarySlopeResidualPoints b P) B
  let T := atHeight (hypersurface R) (D*B)
  let lift (p : S) : U := ⟨p.val.rep,p.property.1.choose⟩
  let y (p : S) := m.equivFun (lift p)
  have ny (p : S) : y p≠0 := m.equivFun.map_ne_zero_iff.mpr (fun eq ↦ p.val.rep_ne_zero (congrArg Subtype.val eq))
  have reach (p : S) : Projectivization.mk K (y p) (ny p)∈T := by
    have original := p.property.1.choose_spec
    have van : eval (y p) R=0 := by simpa only [R,eval_linearPullback,y,e,LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,lift] using original
    obtain ⟨s,same⟩ := Projectivization.exists_smul_eq_mk_rep K (y p) (ny p)
    refine ⟨?_,?_⟩
    · change eval (Projectivization.mk K (y p) (ny p)).rep R=0
      rw [← same,Units.smul_def,ge.1.eval_smul,van,mul_zero]
    · rw [Projectivization.mulHeight_mk]
      have minimum := relMinimum_one_le U (by decide : 1≤1) (by omega)
      exact (height p.val p.property.1.choose).trans ((div_le_self (by positivity) minimum).trans
        (mul_le_mul (le_max_right ..) p.property.2 p.val.mulHeight_pos.le dp.le))
  let f (p : S) : T := ⟨_,reach p⟩
  have inj : Function.Injective f := by
    intro x y eq
    have same : framePoint m ⟨x.val,x.property.1.choose⟩=framePoint m ⟨y.val,y.property.1.choose⟩ := congrArg Subtype.val eq
    exact Subtype.ext (congrArg (fun p : linearPoints U ↦ p.val) (framePoint_injective m same))
  have : Finite T := bound.1.to_subtype
  have cost := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at cost
  rw [Real.mul_rpow dp.le bp.le,← mul_assoc] at bound
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr cost).trans bound.2⟩

/-- After assigning a regular residual to each source direction of height
at most `2 B^(1/8)`, their whole contribution is O_K(B^(39/4)) in the
original coordinates. The individually chosen bases and residual degrees
may vary with the direction. -/
theorem nineBinary_smallSlopeUnion (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),∀ B≥(2:ℝ),∀ A : Set (Point K 2),
      (∀ t∈A,t.mulHeight≤2*B^(1/8:ℝ)) → ∀ (U : A → Submodule K (Vec K 12))
      (b : ∀ t,Basis (Fin 11) K (U t)) (r : A → ℕ) (P : A → Poly K 11),
      (∀ t,r t=2 ∨ r t=3) → (∀ t,geoForm (r t) (P t)) →
      CardBound {q : Point K 12 | ∃ t : A,q∈atHeight (binarySlopeResidualPoints (b t) (P t)) B}
        (C*B^(39/4:ℝ)) := by
  obtain ⟨a,pa,sources⟩ := binarySlope_sourcePointCount K
  obtain ⟨c,pc,fibres⟩ := nineBinary_slopeResidualPointCount pub quad K
  refine ⟨a*c,mul_pos pa pc,?_⟩
  intro B big A small U b r P degree geo
  have one : 1≤B := by linarith
  have positive := zero_lt_one.trans_le one
  have all := sources (B^(1/8:ℝ)) (Real.one_le_rpow one (by norm_num))
  have sub : A⊆atHeight (Set.univ : Set (Point K 2)) (2*B^(1/8:ℝ)) := fun t ht ↦ ⟨Set.mem_univ _,small t ht⟩
  have cover := cardBound_of_set_cover (all.subset sub) {q : Point K 12 | ∃ t : A,q∈atHeight
      (binarySlopeResidualPoints (b t) (P t)) B} (fun t ↦ atHeight (binarySlopeResidualPoints (b t) (P t)) B)
      (fun _ h ↦ h) (by positivity : 0≤c*B^(19/2:ℝ)) (fun t ↦ fibres _ _ _ _ (degree t) (geo t) B big)
  apply cover.weaken
  rw [← Real.rpow_mul_natCast positive.le,show (1/8:ℝ)*(2:ℕ)=1/4 by norm_num,
    show (39/4:ℝ)=1/4+19/2 by norm_num,Real.rpow_add positive (1/4:ℝ) (19/2:ℝ)]
  exact le_of_eq (by ring)

end DimensionGrowth
