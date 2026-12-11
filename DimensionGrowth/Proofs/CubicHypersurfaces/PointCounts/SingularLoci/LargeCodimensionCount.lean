/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCoordinates
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ProjectiveCubicCoefficients
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! Uniform projective counting in arbitrary ambient dimension for cubics
of singular codimension at least seven with at least ten effective variables.
Both good primes and the change of coordinates belong to the original
number-field model. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

/-- Evaluation-minor reconstruction on the transformed cubic either counts its
zero box outright or yields an integral equation retaining the same smooth
block and effective rank. -/
theorem largeCodimension_uniformBlock (good : Claim.goodReduction) (weil : Claim.smoothLeadingFormSum)
    (K : Type) [Field K] [NumberField K] (s : ℕ) :
    let n := 8+s
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly K n, geoForm 3 F → 10≤effective F →
      singularCone (geometric (freezeTrailing (0:Vec K s) F))⊆{0} →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  intro n
  obtain ⟨v,rec⟩ := cubicCoefficient_reconstruction K n
  let d := 3*((n+2).choose 3-1)
  obtain ⟨A,hA,absorb⟩ := constant_times_power_bound (max 1 v) d
  obtain ⟨c,cp,B₁,large⟩ := largeCodimension_integralBlock good weil K s A hA
  refine ⟨max c v,cp.trans_le (le_max_left ..),max 2 B₁,?_⟩
  intro B high F geo rank smooth
  have two := (le_max_left ..).trans high
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have rp := Real.rpow_nonneg bp.le ((n:ℝ)-2)
  rcases rec B one F geo with counted|⟨a,na,coeff⟩
  · exact counted.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) rp)
  let G := a • F
  have gh : G.IsHomogeneous 3 := by
    change (a • F).IsHomogeneous 3
    rw [smul_eq_C_mul];exact geo.1.C_mul a
  have power : v*B^d≤B^A := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) v) (pow_nonneg bp.le _)).trans
    (by simpa only [Real.rpow_natCast] using absorb B two)
  have width : largeCoefficients G (B^A) := fun e he ↦ ⟨(coeff e he).1,fun z ↦ ((coeff e he).2 z).trans power⟩
  have height := Real.one_le_rpow one (zero_le_one.trans hA)
  obtain ⟨P,model,hom,_⟩ := integralFormModel G gh height width
  have eq (e) : (P.coeff e:K)=G.coeff e := by rw [←model,coeff_map]
  have all (e) : integralWidth (P.coeff e:K) (B^A) := by
    rw [eq]
    by_cases he : e∈G.support
    · exact width e he
    · rw [notMem_support_iff.mp he]
      exact ⟨isIntegral_zero,fun z ↦ by simp [finrank_pos.ne'];exact zero_le_one.trans height⟩
  have active : effective G=effective F :=
    congrArg (fun V : Submodule K (Poly K n) ↦ finrank K V) (scaled_partialSpan F id a na)
  have sg : singularCone (geometric (freezeTrailing (0:Vec K s) G))⊆{0} := by
    simpa [G,smul_eq_C_mul,geometric,singularCone,freezeTrailing,na] using smooth
  have result := large B ((le_max_right ..).trans high) P hom all (model.symm ▸ active.symm ▸ rank) (model.symm ▸ sg)
  have same : zeroBox (map (algebraMap (𝓞 K) K) P) B=zeroBox F B := by
    rw [model];ext x;simp [G,zeroBox,smul_eq_C_mul,na]
  rw [same] at result
  exact result.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) rp)

/-- The point bound in high singular codimension over each fixed number field, from good reduction
and the character bound for smooth leading forms. The constant is uniform in the equation,
including its vertex and all changes of coordinates. -/
theorem largeSingularCodimension_of_goodReduction (good : Claim.goodReduction) (weil : Claim.smoothLeadingFormSum) :
    Claim.largeSingularCodimension := by
  intro K _ _ n
  by_cases enough : 9≤n
  swap
  · refine ⟨1,one_pos,?_⟩
    rintro F _ B _ ⟨rank,_⟩
    have total := (vertex_kernel_rank F).2
    omega
  obtain ⟨s,rfl⟩ : ∃ s,n=8+(s+1) := ⟨n-9,by omega⟩
  let n := 8+(s+1)
  let d := (n:ℝ)-2
  obtain ⟨M,hM,coordinates⟩ := largeCodimension_boxCoordinates K s
  obtain ⟨c,cp,B₀,box⟩ := largeCodimension_uniformBlock good weil K (s+1)
  let A := max M B₀
  have ao : 1≤A := hM.trans (le_max_left ..)
  have ap := zero_lt_one.trans_le ao
  refine ⟨c*A^d,mul_pos cp (Real.rpow_pos_of_pos ap _),?_⟩
  rintro F geo B two ⟨active,cod⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  obtain ⟨G,geom,rank,smooth,transfer⟩ := coordinates F geo cod
  have large : B₀≤A*B := (le_max_right M B₀).trans (le_mul_of_one_le_right ap.le one)
  have bound := box (A*B) large G geom (rank ▸ active) smooth
  have up : zeroBox G (M*B)⊆zeroBox G (A*B) := fun x hx ↦ ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩,hx.2⟩
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr ((transfer B one).trans (Set.ncard_le_ncard up bound.1))).trans
    (bound.2.trans_eq ?_)⟩
  change c*(A*B)^d=c*A^d*B^(d+0)
  rw [Real.mul_rpow ap.le bp.le,add_zero,mul_assoc]

end DimensionGrowth
