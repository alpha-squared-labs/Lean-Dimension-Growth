/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurvePuncturedLinearSystems
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineConstructibleCoordinates
public import Mathlib.RingTheory.FinitePresentation

/-! Eliminating all coefficients of a complete linear system gives the
constructible locus of ordered divisors admitting a nonzero vanishing section. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Topology MvPolynomial Module
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open CurveMarkedIdeal

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
  [IsIntegral C] [AlgebraicGeometry.IsNoetherian C] [Algebra k C.functionField]
  (f : C ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))
  (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
  {o : closedPoints C} (U : PuncturedAffineChart (k := k) o)
  {B ι : Type} [CommRing B] [Algebra k B] [IsNoetherianRing B] [Algebra.FiniteType k B]
  [Fintype ι]

include f dim regular scalars in
/-- An ordered moving divisor, with all collision multiplicities, admits a
nonzero vanishing member of the fixed complete linear system on a constructible
subset of the parameter scheme. -/
theorem PuncturedAffineChart.existsSection_incidence (N : ℕ) (e : ι → U.coord →ₐ[k] B) :
    ∃ S : Set (PrimeSpectrum B), IsConstructible S ∧ ∀ b : B →ₐ[k] k,
      parameterPoint b ∈ S ↔ ∃ w : ordinaryDivisorSections (k := k) (N • WeilDivisor.ofPoint o),
        w.val ≠ 0 ∧ ∀ x : closedPoints C, x ≠ o →
          (markMultiplicity (fun i ↦ (U.rationalPointEquiv (b.comp (e i))).val) x : ℤ) ≤
            C.ord w.val x.val := by
  classical
  let L := ordinaryDivisorSections (k := k) (N • WeilDivisor.ofPoint o)
  have : FiniteDimensional k L := (finite_ordinaryDivisorSections f scalars dim regular _).1
  let J := Fin (finrank k L)
  let v := Module.finBasis k L
  let P := MvPolynomial J B
  let φ := IsScalarTower.toAlgHom k B P
  let c (a : P →ₐ[k] k) (j : J) := a (X j)
  let sectionOf (a : P →ₐ[k] k) : L := v.equivFun.symm (c a)
  have sum (a : P →ₐ[k] k) : (sectionOf a).val = ∑ j, a (X j) • (v j).val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (v.equivFun_symm_apply (c a))
  let nonzero : Set (PrimeSpectrum P) := ⋃ j : J, PrimeSpectrum.basicOpen (X j : P)
  have nz_cons : IsConstructible nonzero := IsConstructible.iUnion fun _ ↦ PrimeSpectrum.isConstructible_basicOpen
  have nz_iff (a : P →ₐ[k] k) : parameterPoint a ∈ nonzero ↔ (sectionOf a).val ≠ 0 := by
    have eq : (sectionOf a).val = 0 ↔ c a = 0 := by
      rw [Submodule.coe_eq_zero]
      exact v.equivFun.symm.map_eq_zero_iff
    apply Iff.trans (b := c a ≠ 0) _ eq.not.symm
    rw [Function.ne_iff]
    simp [nonzero,c,parameterPoint,RingHom.mem_ker]
  obtain ⟨T,hT,inc⟩ := U.linearSystem_incidence f dim regular scalars N v X (fun i ↦ φ.comp (e i))
  let W := T ∩ nonzero
  have cons : IsConstructible W := hT.inter nz_cons
  refine ⟨PrimeSpectrum.comap φ.toRingHom '' W,
    PrimeSpectrum.isConstructible_comap_image (RingHom.finitePresentation_algebraMap.mpr inferInstance) cons,fun b ↦ ?_⟩
  rw [parameterPoint_mem_comap_image_iff φ W cons b]
  have mem (a : P →ₐ[k] k) (hab : a.comp φ = b) :
      parameterPoint a ∈ W ↔ (sectionOf a).val ≠ 0 ∧ ∀ x : closedPoints C, x ≠ o →
        (markMultiplicity (fun i ↦ (U.rationalPointEquiv (b.comp (e i))).val) x : ℤ) ≤
          C.ord (sectionOf a).val x.val := by
    change (_ ∧ parameterPoint a ∈ nonzero) ↔ _
    rw [nz_iff]
    by_cases h : (sectionOf a).val = 0
    · simp [h]
    · rw [sum a] at h ⊢
      have compare := inc a h
      simp only [← AlgHom.comp_assoc,hab] at compare
      exact ⟨fun e ↦ ⟨e.2,compare.mp e.1⟩,fun e ↦ ⟨compare.mpr e.2,e.1⟩⟩
  constructor
  · rintro ⟨a,ha,hab⟩
    exact ⟨sectionOf a,(mem a hab).mp ha⟩
  · rintro ⟨w,hw⟩
    let a := aevalTower b (v.equivFun w)
    have hab : a.comp φ = b := AlgHom.ext (aevalTower_toAlgHom b _)
    have ha : sectionOf a = w := by
      change v.equivFun.symm (fun j ↦ aevalTower b (v.equivFun w) (X j)) = _
      simp
    exact ⟨a,(mem a hab).mpr (ha ▸ hw),hab⟩

include f dim regular scalars in
/-- A closed affine presentation of the parameter space turns incidence with
some nonzero section into a bounded-complexity set of scalar coordinates. -/
theorem PuncturedAffineChart.existsSection_coordinates (N : ℕ) (e : ι → U.coord →ₐ[k] B)
    {n : ℕ} (π : Poly k n →ₐ[k] B) (onto : Function.Surjective π) :
    ∃ d, complexity (affinePresentationCoordinates π '' {b : B →ₐ[k] k |
      ∃ w : ordinaryDivisorSections (k := k) (N • WeilDivisor.ofPoint o),
        w.val ≠ 0 ∧ ∀ x : closedPoints C, x ≠ o →
          (markMultiplicity (fun i ↦ (U.rationalPointEquiv (b.comp (e i))).val) x : ℤ) ≤
            C.ord w.val x.val}) d := by
  obtain ⟨S,cons,mem⟩ := U.existsSection_incidence f dim regular scalars N e
  simpa only [affineConstructibleCoordinates,mem] using
    affineConstructibleCoordinates_complexity π onto S cons

end DimensionGrowth.EtaleCompactSections
