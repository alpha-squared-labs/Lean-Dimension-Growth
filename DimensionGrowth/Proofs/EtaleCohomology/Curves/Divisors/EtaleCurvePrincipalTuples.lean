/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveClassLinearSystems
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveOrderedParameters
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveExistentialSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineTuplePresentation
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedPredicates

/-! Nonzero sections of a complete linear system test the punctured class of a
tuple of affine points, including all coincident points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open CurveMarkedIdeal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  [Algebra k C.functionField] (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (dim : topologicalKrullDim C = 1) (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
  {o : closedPoints C} (U : PuncturedAffineChart (k := k) o) {n : ℕ} (π : Poly k n →ₐ[k] U.coord)
local notation "Y" => {x : closedPoints C // x ≠ o}
local notation "q" => divisorParameterClass (ordinaryClosedPrincipalDivisor C dim) o

include f scalars in
theorem orderedTuple_class_zero_iff_section {r : ℕ} (xs : Fin r → Y) :
    (q) (∑ i, WeilDivisor.ofPoint (xs i).val) = 0 ↔
    ∃ w : ordinaryDivisorSections (k := k) (r • WeilDivisor.ofPoint o),
      w.val ≠ 0 ∧ ∀ x : closedPoints C, x ≠ o →
        (markMultiplicity (fun i ↦ (xs i).val) x : ℤ) ≤ C.ord w.val x.val := by
  classical
  let t : CurveOrderedDivisor.Tuple o r := ⟨⟨r,Nat.lt_succ_self r⟩,xs⟩
  let A := CurveOrderedDivisor.divisor o r t
  have test := parameterClass_zero_iff_section f dim o scalars A r
    (CurveOrderedDivisor.divisor_degree o r t) (CurveOrderedDivisor.divisor_nonneg o r t)
    (CurveOrderedDivisor.divisor_away o r t)
  have coeff (x : closedPoints C) : A.coeff x = (markMultiplicity (fun i ↦ (xs i).val) x : ℤ) := by
    simpa only [A,t,markMultiplicity] using CurveOrderedDivisor.divisor_coeff o r t x
  refine test.trans ⟨?_,?_⟩
  · rintro ⟨w,nz,mem,h⟩
    exact ⟨⟨w,mem⟩,nz,fun x away ↦ (coeff x) ▸ h x away⟩
  · rintro ⟨w,nz,h⟩
    exact ⟨w.val,nz,w.property,fun x away ↦ (coeff x).symm ▸ h x away⟩

include f scalars in
/-- Constructibility in a simultaneous affine presentation of all marked points. -/
theorem PuncturedAffineChart.principalTuples_of_presentation (r : ℕ)
    {B : Type} [CommRing B] [Algebra k B] [IsNoetherianRing B] [Algebra.FiniteType k B]
    (P : Poly k (r*n) →ₐ[k] B) (onto : Function.Surjective P) (e : Fin r → U.coord →ₐ[k] B)
    (lifts : Function.Surjective (fun b : B →ₐ[k] k ↦ fun i ↦ b.comp (e i)))
    (coords : ∀ (b : B →ₐ[k] k) i j, affinePresentationCoordinates P b (finProdFinEquiv (i,j)) =
      affinePresentationCoordinates π (b.comp (e i)) j) :
    ∃ b, complexity ((fun xs : Fin r → Y ↦ fun j : Fin (r*n) ↦
      U.pointCoordinates π (xs (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2) ''
      {xs | (q) (∑ i, WeilDivisor.ofPoint (xs i).val) = 0}) b := by
  let reg (x : closedPoints C) := smoothCartier_closedPointDVR f x.val x.property
  obtain ⟨d,hd⟩ := U.existsSection_coordinates f dim reg scalars r e P onto
  let points (b : B →ₐ[k] k) (i : Fin r) := U.rationalPointEquiv (b.comp (e i))
  let xyz (xs : Fin r → Y) (j : Fin (r*n)) :=
    U.pointCoordinates π (xs (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  have eq (b : B →ₐ[k] k) : affinePresentationCoordinates P b = xyz (points b) := by
    funext v
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective v
    simpa only [xyz,points,Equiv.symm_apply_apply,PuncturedAffineChart.pointCoordinates] using coords b i j
  have sur : Function.Surjective points := by
    intro xs
    obtain ⟨b,hb⟩ := lifts (fun i ↦ U.rationalPointEquiv.symm (xs i))
    exact ⟨b,funext fun i ↦ (congrArg U.rationalPointEquiv (congrFun hb i)).trans
      (U.rationalPointEquiv.apply_symm_apply _)⟩
  refine ⟨d,?_⟩
  convert hd using 1
  apply Set.Subset.antisymm
  · rintro _ ⟨xs,h,rfl⟩
    obtain ⟨b,rfl⟩ := sur xs
    exact ⟨b,(orderedTuple_class_zero_iff_section f dim scalars (points b)).mp h,eq b⟩
  · rintro _ ⟨b,h,rfl⟩
    exact ⟨points b,(orderedTuple_class_zero_iff_section f dim scalars (points b)).mpr h,(eq b).symm⟩

include f scalars in
/-- The principal locus of the ordered r-fold affine curve, in the original point
coordinates, is constructible for every r. -/
theorem PuncturedAffineChart.principalTuples_complexity (onto : Function.Surjective π) (r : ℕ) :
    ∃ b, complexity ((fun xs : Fin r → Y ↦ fun j : Fin (r*n) ↦
      U.pointCoordinates π (xs (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2) ''
      {xs | (q) (∑ i, WeilDivisor.ofPoint (xs i).val) = 0}) b := by
  let P := AffineTuplePresentation.presentation π r
  exact U.principalTuples_of_presentation f dim scalars π r P
    (AffineTuplePresentation.presentation_surjective π r) (AffineTuplePresentation.mark π onto r)
    (AffineTuplePresentation.marks_surjective π onto r) (AffineTuplePresentation.coordinates_mark π onto r)

theorem PuncturedAffineChart.coordinateRange_cut (onto : Function.Surjective π) :
    CurveMarkedPredicates.Cut (fun v : Vec k n ↦ v ∈ Set.range (U.pointCoordinates π)) := by
  obtain ⟨b,h⟩ := affineConstructibleCoordinates_complexity π onto Set.univ Topology.IsConstructible.univ
  refine ⟨b,?_⟩
  convert h using 1
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨U.rationalPointEquiv.symm x,Set.mem_univ _,rfl⟩
  · rintro ⟨e,_,rfl⟩
    exact ⟨U.rationalPointEquiv e,by simp only [PuncturedAffineChart.pointCoordinates,Equiv.symm_apply_apply]⟩

include f scalars in
theorem PuncturedAffineChart.principalTuples_test (onto : Function.Surjective π) (r : ℕ) :
    CurveMarkedPredicates.Test (U.pointCoordinates π) (fun xs : Fin r → Y ↦
      (q) (∑ i, WeilDivisor.ofPoint (xs i).val) = 0) :=
  CurveMarkedPredicates.Test.of_flat _ (U.pointCoordinates_injective π onto)
    (U.principalTuples_complexity f dim scalars π onto r)

end DimensionGrowth.EtaleCompactSections
