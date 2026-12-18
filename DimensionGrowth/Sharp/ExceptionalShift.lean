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

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementCount
public import DimensionGrowth.Sharp.ShiftDegree
public import DimensionGrowth.Sharp.ShiftDescent
public import DimensionGrowth.Sharp.ShiftMultiples
public import DimensionGrowth.Sharp.Transfer
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalCubicGaussFibres
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MidpointDisplacementCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpShift

theorem SharpShift.componentHeight
    (K : Type) [Field K] [NumberField K] (d b M : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (prev : sharpHypersurfaceAt K d 3) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+3)), geoForm 3 F → singularCodim F 4 → d+3-effective F<b →
      ∀ (P : Ideal (Poly (Alg K) (d+3))) (e δ : ℕ),
        vanishingIdeal (Alg K) (exceptionalT (geometric F) b)≤P → IsProjectiveIdeal P →
        DimDegree P e δ → 0<δ → δ≤M → ∀ R ≥ (2:ℝ),
        CardBound (atHeight (geometricIdealPoints K P) R) (C*R^d) := by
  obtain ⟨C,cp,count⟩ := geometricCount K (d+2) M d (by omega) 3 (sharpTransferAt K (d+2) d 3 (by decide) prev)
  refine ⟨C,cp,?_⟩
  intro F geo cod vertexDim P e δ below pr degree pos cap
  let S := exceptionalT (geometric F) b
  have bound := affineDim_le_of_dimAtMost (exceptionalMidpoint_dimension hn ambient geo cod vertexDim)
  have dim := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor below)
    (Ideal.Quotient.factor_surjective _)).trans bound
  rw [coneDimension_of_dimDegree _ pr degree] at dim
  have natural : e+1≤d+3-2 := by exact_mod_cast dim
  apply count P e δ pr degree pos cap (by omega)
  intro h
  subst e
  exact Result.sharpShiftDegree K (d+3) b F hn ambient geo cod vertexDim P δ below pr (by simpa using degree) pos

theorem SharpShift.directionHeight
    (K : Type) [Field K] [NumberField K] (d b : ℕ) (hn : 10≤d+3) (ambient : d+3=b+6)
    (prev : sharpHypersurfaceAt K d 3) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+3)), geoForm 3 F → singularCodim F 4 → d+3-effective F<b →
      ∀ R ≥ (2:ℝ), CardBound (atHeight {p : Point K (d+3) | geomGrid (exceptionalT (geometric F) b) p.rep} R)
        (C*R^d) := by
  classical
  obtain ⟨M,cover⟩ := exceptionalT_projectiveCover (d+3) (by omega)
  obtain ⟨a,pos,count⟩ := componentHeight K d b M hn ambient prev
  refine ⟨((M:ℝ)+1)*a,by positivity,?_⟩
  intro F geo cod vertexDim R two
  obtain ⟨l,degreeSum,pieces,contains⟩ := cover (Alg K) (geometric F) (by norm_num) (geo.1.map _) b
  let pts (i : Fin l.length) := atHeight (geometricIdealPoints K (l.get i).1) R
  have each (i : Fin l.length) : CardBound (pts i) (a*R^d) := by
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
      (pow_nonneg (by linarith) _)
  · rintro p ⟨inT,height⟩
    let ι := algebraMap K (Alg K)
    have nz : extendVec ι p.rep ≠ 0 := by
      intro z
      apply p.rep_ne_zero
      exact funext fun i ↦ ι.injective ((congrFun z i).trans (map_zero ι).symm)
    obtain ⟨t,ht,onT⟩ := contains _ inT nz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i,onT,height⟩


def Claim.cubicExceptionalShift : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ), 10 ≤ n → n=b+6 →
    sharpHypersurfaceAt K (n-3) 3 → ∃ C > (0:ℝ), ∀ (F : Poly K n) (L : ℝ),
    geoForm 3 F → singularCodim F 4 → n-effective F < b → 1 ≤ L →
    CardBound {h ∈ integralBox K n L | geomGrid (exceptionalT (geometric F) b) h}
      (C*L^((n:ℝ)-3))

theorem Result.cubicExceptionalShift : Claim.cubicExceptionalShift := by
  intro K _ _ n b hn ambient prev
  obtain ⟨d,rfl⟩ : ∃ d, n=d+3 := ⟨n-3,by omega⟩
  obtain ⟨a,pos,directions⟩ := directionHeight K d b hn ambient (by simpa using prev)
  obtain ⟨C,hc,lift⟩ := directionCount K (d+3) d a
    (by exact_mod_cast (show 2 ≤ d by omega)) pos
  refine ⟨C,hc,?_⟩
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
  have total := lift points {x | geomGrid S x} lies (fun R hr ↦ by
    rw [Real.rpow_natCast]
    exact directions F geo cod short R hr) L lo
  simpa using total

end DimensionGrowth
