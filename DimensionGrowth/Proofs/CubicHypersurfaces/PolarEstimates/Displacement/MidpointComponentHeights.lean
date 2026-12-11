/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointCubicProjection
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ParameterSurfaceHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularSpaces
import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeOneSubspace
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionSeparation

/-! Relative height bounds on the geometric components of the midpoint
exceptional locus. Every constant is uniform in the cubic, in its
components, and in their fields of definition. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- No affine codimension-two linear component can lie in the closure of
the exceptional directions. Two normal derivatives would give too large
a singular locus on the original cubic. -/
theorem exceptionalMidpoint_topDegree_ge_two {K : Type} [Field K] [CharZero K]
    {n b : ℕ} {F : Poly K n} (ambient : n=b+6) (hom : F.IsHomogeneous 3) (cod : singularCodim F 4)
    (P : Ideal (Poly (Alg K) n)) (prime : IsProjectiveIdeal P) {δ : ℕ} (positive : 0<δ)
    (degree : DimDegree P (n-3) δ) (le : vanishingIdeal (Alg K) (exceptionalT (geometric F) b)≤P) :
    2≤δ := by
  by_contra! low
  obtain rfl : δ=1 := by omega
  obtain ⟨U,size,eq⟩ := degreeOne_projective_subspace P prime degree
  have vanish (x) (hx : x ∈ U) : eval x (geometric F)=0 := by
    have onP : x∈zeroLocus (Alg K) P := eq ▸ hx
    exact onP _ (le (show geometric F∈vanishingIdeal (Alg K) (exceptionalT (geometric F) b) from fun y hy ↦ hy.1))
  obtain ⟨s,dim,arith⟩ := cod
  have lower := codimTwoSpace_singularDimension (e:=b+2) (hom.map _) (by omega) U (by omega) vanish
  change (↑(b+2):WithBot ℕ∞)≤affineDim (singularCone (geometric F)) at lower
  rw [dim] at lower
  have : b+2≤s := by exact_mod_cast lower
  omega

private def midpointComponentOver (K : Type) [Field K] [CharZero K] (n b : ℕ)
    (P : Ideal (Poly (Alg K) n)) : Prop :=
  ∃ F : Poly K n, geoForm 3 F ∧ singularCodim F 4 ∧ n-effective F<b ∧
    topComponent (exceptionalT (geometric F) b) (zeroLocus (Alg K) P) (n-2)

/-- For a descended cubic component, the low-base bound applies in the
actual target coordinates of the height-controlled projection. -/
private theorem midpoint_descendedCubic_height (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (K : Type) [Field K] [NumberField K] (d b : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (ε : ℝ) (loss : 0<ε) :
    ∃ C > (0:ℝ), ∀ I : Ideal (Poly K (d+3)), IsProjectiveIdeal I → DimDegree I d 3 → primeGeometric I →
      midpointComponentOver K (d+3) b (I.map (MvPolynomial.map (algebraMap K (Alg K)))) →
      ∀ B ≥ (2:ℝ), CardBound (atHeight (idealPoints I) B) (C*B^((d:ℝ)+ε)) := by
  obtain ⟨_,projectField⟩ := projection (d+2) 3 (by decide)
  obtain ⟨c,_,project⟩ := projectField K
  obtain ⟨a,pa,base⟩ := bases K (d+2) ε loss
  let M := max 1 c
  have mo : 1≤M := le_max_left ..
  let u := (d:ℝ)+ε
  refine ⟨3*a*M^u,by positivity,?_⟩
  intro I prime degree absolute eligible B two
  obtain ⟨F,geo,cod,short,comp⟩ := eligible
  rw [zeroLocus_extend_coefficients] at comp
  obtain ⟨A,Q,_,integral,geom,count⟩ := project I d prime absolute degree
  have deg : coneDegree (zeroLocus (Alg K) I) (d+3-3) 3 := by
    let φ := MvPolynomial.map (σ:=Fin (d+3)) (algebraMap K (Alg K))
    have over := (dimDegree_map_coefficients (algebraMap K (Alg K)) I prime.1).mpr degree
    change DimDegree (vanishingIdeal _ (zeroLocus (Alg K) I)) _ _
    rw [←zeroLocus_extend_coefficients (E:=Alg K),vanishingIdeal_zeroLocus_eq_radical,
      (show (I.map φ).IsPrime from absolute).radical,Nat.add_sub_cancel]
    exact over
  have rank := exceptionalCubic_projectionSixVariables geometry hn ambient (by omega) geo cod short comp deg integral geom
  have bp : 0≤B := by linarith
  have enlarge : B≤M*B := le_mul_of_one_le_left bp mo
  have cap := base Q integral (M*B) (two.trans enlarge) rank
  have exp : ((d+2:ℕ):ℝ)-2+ε=u := by push_cast; dsimp [u]; ring
  rw [exp] at cap
  have inc : atHeight (hypersurface Q) (c*B) ⊆ atHeight (hypersurface Q) (M*B) := by
    intro x hx
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) bp)⟩
  have num := (count B two).trans (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard inc cap.1))
  refine ⟨atHeight_finite _ _,(show ((atHeight (idealPoints I) B).ncard:ℝ)≤
    3*((atHeight (hypersurface Q) (M*B)).ncard:ℝ) by exact_mod_cast num).trans ?_⟩
  calc
    _ ≤ 3*(a*(M*B)^u) := mul_le_mul_of_nonneg_left cap.2 (by norm_num)
    _ = _ := by rw [Real.mul_rpow (zero_le_one.trans mo) bp]; dsimp only [u]; ring

/-- Every degree-bounded component of the closure has the required
height estimate. Lower-dimensional components, including linear ones,
and components defined only over extensions have the same uniform bound. -/
theorem exceptionalMidpoint_componentHeight_of_fixedDegrees (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (quad : Claim.quadrics) (higher : FixedHigherDegreeHypersurfaceBounds) (desc : Claim.conjugateIntersection)
    (K : Type) [Field K] [NumberField K] (d b M : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (ε : ℝ) (loss : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+3)), geoForm 3 F → singularCodim F 4 → d+3-effective F<b →
      ∀ (P : Ideal (Poly (Alg K) (d+3))) (e δ : ℕ),
        vanishingIdeal (Alg K) (exceptionalT (geometric F) b)≤P → IsProjectiveIdeal P →
        DimDegree P e δ → 0<δ → δ≤M → ∀ R ≥ (2:ℝ),
        CardBound (atHeight (geometricIdealPoints K P) R) (C*R^((d:ℝ)+ε)) := by
  let ok := midpointComponentOver K (d+3) b
  obtain ⟨C,cp,count⟩ := geometricComponents_height_count_on K (d+2) M d (by omega) ε loss ok (by
    intro δ lower _
    by_cases three : δ=3
    · subst δ
      exact midpoint_descendedCubic_height geometry bases projection K d b hn ambient ε loss
    obtain ⟨A,pos,bound⟩ := projectiveBound_of_projection projection desc K (d+2) d δ lower ε loss (by
      by_cases two : δ=2
      · subst δ
        obtain ⟨c,pc,est⟩ := quad K (d+2) ε loss
        exact ⟨c,pc,fun G hg B hb ↦ by simpa using est G hg B hb⟩
      exact higher K d δ (by omega) (by omega) ε loss)
    exact ⟨A,pos,fun I hi deg _ _ ↦ bound I hi deg⟩)
  refine ⟨C,cp,?_⟩
  intro F geo cod vertexDim P e δ below pr degree pos cap
  let S := exceptionalT (geometric F) b
  have bound := affineDim_le_of_dimAtMost (geometry K (d+3) b F hn ambient geo cod vertexDim).1
  have dim := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor below)
    (Ideal.Quotient.factor_surjective _)).trans bound
  rw [coneDimension_of_dimDegree _ pr degree] at dim
  have natural : e+1≤d+3-2 := by exact_mod_cast dim
  apply count P e δ pr degree pos cap (by omega)
  rintro rfl
  have eq : vanishingIdeal (Alg K) (zeroLocus (Alg K) P)=P := (vanishingIdeal_zeroLocus_eq_radical P).trans pr.2.1.radical
  refine ⟨exceptionalMidpoint_topDegree_ge_two ambient geo.1 cod P pr pos (by simpa using degree) below,
    F,geo,cod,vertexDim,?_⟩
  refine ⟨by unfold algebraicSet; rw [eq],by rw [eq]; exact pr.2.1,?_,zeroLocus_anti_mono below⟩
  rw [affineDim,eq,coneDimension_of_dimDegree _ pr degree]
  congr 1

theorem exceptionalMidpoint_componentHeight (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (quad : Claim.quadrics) (pub : Claim.publishedCounting) (desc : Claim.conjugateIntersection)
    (K : Type) [Field K] [NumberField K] (d b M : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (ε : ℝ) (loss : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+3)), geoForm 3 F → singularCodim F 4 → d+3-effective F<b →
      ∀ (P : Ideal (Poly (Alg K) (d+3))) (e δ : ℕ),
        vanishingIdeal (Alg K) (exceptionalT (geometric F) b)≤P → IsProjectiveIdeal P →
        DimDegree P e δ → 0<δ → δ≤M → ∀ R ≥ (2:ℝ),
        CardBound (atHeight (geometricIdealPoints K P) R) (C*R^((d:ℝ)+ε)) :=
  exceptionalMidpoint_componentHeight_of_fixedDegrees geometry bases projection quad (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc K d b M hn ambient ε loss

end DimensionGrowth
