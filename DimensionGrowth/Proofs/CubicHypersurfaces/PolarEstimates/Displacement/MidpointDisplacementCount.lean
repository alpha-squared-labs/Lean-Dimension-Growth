/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentCover
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentHeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ProjectiveConeBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling

/-! Counting the actual exceptional midpoint displacements in the
original balanced box over an arbitrary fixed number field. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- All projective directions of the exceptional midpoint set obey
dimension growth in the original height, uniformly in the cubic. -/
theorem exceptionalMidpoint_directionHeight_of_fixedDegrees (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (quad : Claim.quadrics) (higher : FixedHigherDegreeHypersurfaceBounds) (desc : Claim.conjugateIntersection)
    (K : Type) [Field K] [NumberField K] (d b : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (ε : ℝ) (loss : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+3)), geoForm 3 F → singularCodim F 4 → d+3-effective F<b →
      ∀ R ≥ (2:ℝ), CardBound (atHeight {p : Point K (d+3) | geomGrid (exceptionalT (geometric F) b) p.rep} R)
        (C*R^((d:ℝ)+ε)) := by
  classical
  obtain ⟨M,cover⟩ := exceptionalT_projectiveCover (d+3) (by omega)
  obtain ⟨a,pos,count⟩ := exceptionalMidpoint_componentHeight_of_fixedDegrees geometry bases projection quad higher desc K d b M
    hn ambient ε loss
  refine ⟨((M:ℝ)+1)*a,by positivity,?_⟩
  intro F geo cod vertexDim R two
  obtain ⟨l,degreeSum,pieces,contains⟩ := cover (Alg K) (geometric F) (by norm_num) (geo.1.map _) b
  let pts (i : Fin l.length) := atHeight (geometricIdealPoints K (l.get i).1) R
  have each (i : Fin l.length) : CardBound (pts i) (a*R^((d:ℝ)+ε)) := by
    obtain ⟨below,prime,positive,deg⟩ := pieces _ (l.get_mem i)
    have cap := (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
      (List.mem_map_of_mem (f:=fun t : Ideal (Poly (Alg K) (d+3)) × ℕ × ℕ ↦ t.2.2) (l.get_mem i))).trans degreeSum
    exact count F geo cod vertexDim _ _ _ below prime deg positive cap R two
  apply (cardBound_of_finite_cover _ pts ?_ each).weaken
  · have len := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro j hj
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      exact (pieces t ht).2.2.1)
    have hncard : l.length≤M := (by simpa using len : l.length≤(l.map (fun t ↦ t.2.2)).sum).trans degreeSum
    rw [Fintype.card_fin,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hncard).trans (by linarith)) pos.le)
      (Real.rpow_nonneg (by linarith) _)
  · rintro p ⟨inT,height⟩
    let ι := algebraMap K (Alg K)
    have nz : extendVec ι p.rep ≠ 0 := by
      intro z
      apply p.rep_ne_zero
      exact funext fun i ↦ ι.injective ((congrFun z i).trans (map_zero ι).symm)
    obtain ⟨t,ht,onT⟩ := contains _ inT nz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i,onT,height⟩

theorem exceptionalMidpoint_directionHeight (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (quad : Claim.quadrics) (pub : Claim.publishedCounting) (desc : Claim.conjugateIntersection)
    (K : Type) [Field K] [NumberField K] (d b : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (ε : ℝ) (loss : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+3)), geoForm 3 F → singularCodim F 4 → d+3-effective F<b →
      ∀ R ≥ (2:ℝ), CardBound (atHeight {p : Point K (d+3) | geomGrid (exceptionalT (geometric F) b) p.rep} R)
        (C*R^((d:ℝ)+ε)) :=
  exceptionalMidpoint_directionHeight_of_fixedDegrees geometry bases projection quad (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc K d b hn ambient ε loss

/-- The projective estimate, summed over all balanced multiples on
each direction, is the original displacement estimate `Claim.originalExceptionalDirections`. -/
theorem originalExceptionalDirections_of_fixedDegrees (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (quad : Claim.quadrics) (higher : FixedHigherDegreeHypersurfaceBounds) (desc : Claim.conjugateIntersection) :
    Claim.originalExceptionalDirections := by
  intro K _ _ n b η hn ambient loss
  obtain ⟨d,rfl⟩ : ∃ d, n=d+3 := ⟨n-3,by omega⟩
  have τ := half_pos loss
  obtain ⟨a,pos,directions⟩ := exceptionalMidpoint_directionHeight_of_fixedDegrees geometry bases projection quad higher desc K d b
    hn ambient (η/2) τ
  have du : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  obtain ⟨C,_,lift⟩ := integralVectors_of_projectiveDirections K (d+3) d a (η/2) du pos τ
  refine ⟨C,?_⟩
  intro F L geo cod short lo
  let S := exceptionalT (geometric F) b
  let points := {p : Point K (d+3) | geomGrid S p.rep}
  have lies (x : Vec K (d+3)) (hx : geomGrid S x) (nz : x≠0) : Projectivization.mk K x nz ∈ points := by
    obtain ⟨u,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x nz
    let ι := algebraMap K (Alg K)
    change (u:K) • x=(Projectivization.mk K x nz).rep at rep
    change extendVec ι (Projectivization.mk K x nz).rep∈S
    rw [←rep,show extendVec ι ((u:K) • x)=ι (u:K) • extendVec ι x from funext fun i ↦ ι.map_mul _ _]
    exact (exceptionalT_smul_iff (geo.1.map _) ((map_ne_zero ι).mpr u.ne_zero) _ b).mpr hx
  have total := lift points {x | geomGrid S x} lies (directions F geo cod short) L lo
  convert total using 2
  push_cast
  ring

theorem originalExceptionalDirections_of_components (geometry : Claim.topShiftComponents)
    (bases : Claim.basesThroughFour) (projection : Claim.finiteProjection)
    (quad : Claim.quadrics) (pub : Claim.publishedCounting) (desc : Claim.conjugateIntersection) :
    Claim.originalExceptionalDirections :=
  originalExceptionalDirections_of_fixedDegrees geometry bases projection quad (fixedHigherDegreeHypersurfaceBounds_of_published pub) desc

end DimensionGrowth
