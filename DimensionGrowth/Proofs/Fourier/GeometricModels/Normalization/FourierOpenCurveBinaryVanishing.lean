/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveTwoPowerDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleFunctionFieldHigherUnits

/-! Ordinary binary cohomology of an open in a smooth proper geometric
curve. One omitted closed point absorbs the degree of every divisor
lifted from the open, even when several points have been removed. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {U C : Scheme.{0}} [IsIntegral C] [IsIntegral U]
    (p : C ⟶ Spec (.of K)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    (j : U ⟶ C) [IsOpenImmersion j] (dim : topologicalKrullDim C = 1)

include p dim in
/-- Multiplication by two on the étale Picard group of the open is
surjective as soon as it misses a closed point of the proper curve. -/
theorem fourierOpenCurve_picardHalves (o : closedPoints C) (miss : o.val ∉ Set.range j) :
    Function.Surjective (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits U) 1) 2) := by
  classical
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian C := {}
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  have : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U := {}
  have : SmoothOfRelativeDimension 1 (j ≫ p) := smoothOfRelativeDimension_comp (n := 0) (m := 1) j p
  have du := openCurve_dimension p dim j
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace p
  let points (x : closedPoints U) : closedPoints C := ⟨j x.val,j.closedPoints_subset_preimage_closedPoints x.property⟩
  have inj : Function.Injective points := fun x y h ↦ Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val h))
  let res := WeilDivisor.pullback inj
  let fieldRes := (Units.mapEquiv (asIso j.functionFieldMap).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive
  have principal (a : Additive C.functionFieldˣ) :
      res (ordinaryClosedPrincipalDivisor C dim a) = ordinaryClosedPrincipalDivisor U du (fieldRes a) := by
    apply WeilDivisor.ext
    intro x
    have : IsDiscreteValuationRing (C.presheaf.stalk (j x.val)) :=
      smoothCartier_closedPointDVR p _ (points x).property
    have := smoothCartier_closedPointDVR (j ≫ p) x.val x.property
    let yC := curveClosedEquivCodimensionOne dim (points x)
    let xU := curveClosedEquivCodimensionOne du x
    have : IsDiscreteValuationRing (C.presheaf.stalk yC.val) :=
      smoothCartier_closedPointDVR p _ (points x).property
    have : IsDiscreteValuationRing (U.presheaf.stalk xU.val) :=
      smoothCartier_closedPointDVR (j ≫ p) x.val x.property
    have hc := ordinaryCurveOrder_eq_cartierLocalOrder C yC a
    have hu := ordinaryCurveOrder_eq_cartierLocalOrder U xU (fieldRes a)
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor] at hc hu
    rw [WeilDivisor.coeff_pullback,ordinaryClosedPrincipalDivisor_coeff,ordinaryClosedPrincipalDivisor_coeff]
    exact hc.trans ((cartierLocalOrder_open j x.val a).symm.trans hu.symm)
  let pic := smoothCurveWeilClassEtalePicard (j ≫ p) du
  let q := QuotientAddGroup.mk' (ordinaryClosedPrincipalDivisor U du).range
  intro z
  obtain ⟨D,hD⟩ := QuotientAddGroup.mk'_surjective _ (pic.symm z)
  let lift := WeilDivisor.pushforward points D
  let adjusted := lift - WeilDivisor.degree lift • WeilDivisor.ofPoint o
  have deg : WeilDivisor.degree adjusted = 0 := by simp [adjusted]
  have off : o ∉ Set.range points := fun ⟨x,h⟩ ↦ miss ⟨x.val,congrArg Subtype.val h⟩
  have restrict : res adjusted = D := by
    dsimp only [adjusted,res]
    rw [map_sub,map_zsmul,WeilDivisor.pullback_ofPoint_of_notMem_range inj off,smul_zero,sub_zero]
    exact WeilDivisor.pullback_pushforward inj D
  obtain ⟨E,a,div⟩ := geometricCurve_ordinaryDegreeZeroDivision p dim adjusted deg
  have zero : q (ordinaryClosedPrincipalDivisor U du (fieldRes a)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  have half := congrArg (fun W ↦ q (res W)) div
  change q (res adjusted) = q (res (2 • E + _)) at half
  rw [restrict,map_add,map_nsmul,principal,map_add,map_nsmul,zero,add_zero] at half
  refine ⟨pic (q (res E)),?_⟩
  change 2 • pic (q (res E)) = z
  rw [← map_nsmul,← half,hD,pic.apply_symm_apply]

include p dim in
/-- The original small étale groups with constant coefficients of every
binary precision vanish in all degrees strictly above one. -/
theorem fourierOpenCurve_binaryHigher (o : closedPoints C) (miss : o.val ∉ Set.range j)
    (a d : ℕ) : Subsingleton (ordinaryTwoPowerCohomology U a (d+2)) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian C := {}
  have : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have du := openCurve_dimension p dim j
  cases d with
  | zero =>
    apply ordinaryTwoPowerCohomology_of_modTwo
    have sur := fourierOpenCurve_picardHalves p j dim o miss
    have : Subsingleton (Sheaf.H.{0} (etaleUnits U) 1 ⧸ (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits U) 1) 2).range) := by
      rw [AddMonoidHom.range_eq_top.mpr sur]
      exact QuotientAddGroup.subsingleton_quotient_top
    unfold ordinaryTwoPowerCohomology
    rw [pow_one]
    exact (geometricCurveModTwoPicard (j ≫ p) du).injective.subsingleton
  | succ d =>
    exact geometricCurve_binary_H_ge_three (j ≫ p) du (twoUnit_of_base (j ≫ p)) d a

end DimensionGrowth.EtaleCompactSections
