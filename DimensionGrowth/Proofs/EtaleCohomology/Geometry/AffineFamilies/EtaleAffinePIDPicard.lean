/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePicardOnePuncture
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.KrullDimension.PID

/-! The étale Picard group of a smooth affine geometric curve with principal
ideal coordinate ring vanishes, as witnessed by its actual rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : CommRingCat.{0}} [IsDomain R] [IsPrincipalIdealRing R]
variable [IsNoetherian (Spec R)] {k : Type} [Field k]
  (f : (Spec R) ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim (Spec R) = 1)

include f in
/-- On a smooth affine curve whose coordinate ring is a PID, every closed
point is the entire divisor of the generator of its prime ideal. -/
theorem pidCurve_point_principal (x : closedPoints (Spec R)) :
    ∃ a : Additive (Spec R).functionFieldˣ, ordinaryClosedPrincipalDivisor (Spec R) dim a = WeilDivisor.ofPoint x := by
  let P := x.val.asIdeal
  let b := Submodule.IsPrincipal.generator P
  have gen : Ideal.span {b} = P := Ideal.span_singleton_generator P
  have nP : P ≠ ⊥ := by
    intro zero
    apply closedPoint_ne_curveGeneric x dim
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext zero
  have nb : b ≠ 0 := fun h ↦ nP ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero P).mpr h)
  let a := Units.mk0 (algebraMap R (Spec R).functionField b) (by simpa only [map_zero] using (IsFractionRing.injective R (Spec R).functionField).ne nb)
  have val (y : (Spec R)) : algebraMap ((Spec R).presheaf.stalk y) (Spec R).functionField (StructureSheaf.toStalk R y b) =
      algebraMap R (Spec R).functionField b :=
    ConcreteCategory.congr_hom (StructureSheaf.toStalk_stalkSpecializes ((genericPoint_spec (Spec R)).specializes trivial : genericPoint (Spec R) ⤳ y)) b
  refine ⟨Additive.ofMul a, WeilDivisor.ext ?_⟩
  intro y
  rw [ordinaryClosedPrincipalDivisor_coeff]
  change (Spec R).ord (algebraMap R (Spec R).functionField b) y.val = _
  rw [← val y.val]
  let S := (Spec R).presheaf.stalk y.val
  let : Algebra R S := (StructureSheaf.toStalk R y.val).hom.toAlgebra
  have : IsLocalization.AtPrime S y.val.asIdeal := StructureSheaf.IsLocalization.to_stalk R y.val
  have := smoothCartier_closedPointDVR f y.val y.property
  by_cases eq : y = x
  · subst x
    rw [WeilDivisor.coeff_ofPoint_self]
    apply Scheme.ord_algebraMap_irreducible
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    dsimp only [P] at gen
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal y.val.asIdeal S, ← gen, Ideal.map_span, Set.image_singleton]
    rfl
  · rw [WeilDivisor.coeff_ofPoint_of_ne eq]
    apply Scheme.ord_algebraMap_eq_zero_of_isUnit
    apply (IsLocalization.AtPrime.isUnit_to_map_iff S y.val.asIdeal b).mpr
    intro h
    have le : P ≤ y.val.asIdeal := gen ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
    apply eq
    apply Subtype.ext
    apply PrimeSpectrum.ext
    exact ((x.val.isClosed_singleton_iff_isMaximal.mp x.property).eq_of_le y.val.isPrime.ne_top le).symm

include f in
/-- All Weil divisors are ordinary principal divisors on a smooth affine
geometric curve with principal ideal ring of coordinates. -/
theorem pidCurve_principal_surjective :
    Function.Surjective (ordinaryClosedPrincipalDivisor (Spec R) dim) := by
  intro d
  change d ∈ (ordinaryClosedPrincipalDivisor (Spec R) dim).range
  apply WeilDivisor.induction_add_ofPoint (P := fun v ↦ v ∈ (ordinaryClosedPrincipalDivisor (Spec R) dim).range) _ _ d
  · exact AddSubgroup.zero_mem _
  · intro t x
    exact AddSubgroup.add_mem_cancel_right _ (pidCurve_point_principal f dim x)

include dim in
/-- Actual first étale cohomology of units vanishes on this affine curve. -/
theorem pidCurve_units_H1 [IsAlgClosed k] [LocallyOfFiniteType f] :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec R)) 1) := by
  have surj := pidCurve_principal_surjective f dim
  have hq : Subsingleton (WeilDivisor (closedPoints (Spec R)) ⧸ (ordinaryClosedPrincipalDivisor (Spec R) dim).range) := by
    rw [AddMonoidHom.range_eq_top.mpr surj]
    exact QuotientAddGroup.subsingleton_quotient_top
  exact (smoothCurveWeilClassEtalePicard f dim).symm.injective.subsingleton

/-- Over an algebraically closed field the actual small étale H¹ of units
on the affine line is zero. -/
theorem affineLine_units_H1 (K : Type) [Field K] [IsAlgClosed K] :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of (Polynomial K)))) 1) := by
  let base := Spec (CommRingCat.of K)
  let e := (MvPolynomial.uniqueAlgEquiv K (ULift (Fin 1))).toRingEquiv.toCommRingCatIso
  let i := (Scheme.Spec.mapIso e.op).hom ≫ (AffineSpace.SpecIso (ULift (Fin 1)) (.of K)).inv
  have : IsIso i := by dsimp only [i]; infer_instance
  let g := i ≫ (AffineSpace (ULift (Fin 1)) base ↘ base)
  have : SmoothOfRelativeDimension 1 g :=
    smoothOfRelativeDimension_comp (n := 0) (m := 1) i _
  have dimA : topologicalKrullDim (Spec (.of (Polynomial K))) = 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Polynomial K)).trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K))
  exact pidCurve_units_H1 g dimA

section Compactification
variable [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (base : C ⟶ Spec (.of k)) [LocallyOfFiniteType base] [SmoothOfRelativeDimension 1 base]
  (j : Spec R ⟶ C) [IsOpenImmersion j] (o : closedPoints C)
  (outside : ∀ x : C, x ∈ Set.range j ↔ x ≠ o.val)
  (dimC : topologicalKrullDim C = 1)
  (hp : ∀ a, WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dimC a) = 0)

include base j o outside dim hp in
/-- If deleting one closed point gives a PID chart, the product formula
makes every degree-zero divisor on the full curve principal. -/
theorem pidChart_degreeZero_principal (D : WeilDivisor (closedPoints C)) (hD : WeilDivisor.degree D = 0) :
    ∃ a, ordinaryClosedPrincipalDivisor C dimC a = D := by
  have : SmoothOfRelativeDimension 1 (j ≫ base) := smoothOfRelativeDimension_comp (n := 0) (m := 1) j base
  have := pidCurve_units_H1 (j ≫ base) dim
  let e := degreeZeroWeilPuncturedEtalePicard base j o outside dimC dim hp
  have := e.injective.subsingleton
  let z : WeilDivisor.degreeZeroSubgroup (closedPoints C) := ⟨D,hD⟩
  have hz := (QuotientAddGroup.eq_zero_iff (N := (DivisorMoving.degreeZeroPrincipal
    (ordinaryClosedPrincipalDivisor C dimC) hp).range) z).mp (Subsingleton.elim _ _)
  obtain ⟨a,ha⟩ := hz
  exact ⟨a,congrArg Subtype.val ha⟩
end Compactification
end DimensionGrowth.EtaleCompactSections
