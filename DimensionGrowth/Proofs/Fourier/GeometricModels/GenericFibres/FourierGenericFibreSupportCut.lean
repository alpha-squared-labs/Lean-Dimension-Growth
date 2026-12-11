/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenMapCanonicalCut
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-! Specializing the actual canonical open/closed cut over one principal
parameter open. The specialization map itself need not be open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.Fourier
open EndpointOrthogonality BettiPhaseGraph Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] [IsDomain A] {n : ℕ}
local notation "P" A:arg => MvPolynomial (Fin n) A
local notation "fib" φ:arg => PrimeSpectrum.comap (MvPolynomial.map (σ := Fin n) φ)

/-- All field specializations in one nonempty principal open commute with
the topological closure of the given constructible subset of affine space. -/
theorem constructibleClosure_genericFibre (W : Set (PrimeSpectrum (P A))) (cons : IsConstructible W) :
    ∃ h : A, h ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : A →+* K), φ h ≠ 0 →
      (fib φ) ⁻¹' closure W = closure ((fib φ) ⁻¹' W) := by
  classical
  have basic (C : PrimeSpectrum.BasicConstructibleSetData (P A)) :
      ∃ h : A, h ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : A →+* K), φ h ≠ 0 →
        (fib φ) ⁻¹' closure C.toSet = closure ((fib φ) ⁻¹' C.toSet) := by
    let I := Ideal.span (Set.range C.g)
    have cell : C.toSet = PrimeSpectrum.zeroLocus (I : Set _) ∩ (PrimeSpectrum.basicOpen C.f : Set _) := by
      rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
      rfl
    obtain ⟨h, hn, good⟩ := polynomialSaturation_generic I C.f
    refine ⟨h, hn, fun K _ φ nz ↦ ?_⟩
    let f := MvPolynomial.map (σ := Fin n) φ
    have pre (J : Ideal (P A)) : (fib φ) ⁻¹' PrimeSpectrum.zeroLocus (J : Set _) =
        PrimeSpectrum.zeroLocus (J.map f : Set _) := by
      ext p
      exact Ideal.map_le_iff_le_comap.symm
    have op : (fib φ) ⁻¹' (PrimeSpectrum.basicOpen C.f : Set _) = (PrimeSpectrum.basicOpen (f C.f) : Set _) := rfl
    rw [cell, closure_polynomialChart, Set.preimage_inter, pre, op, pre I, closure_polynomialChart, good K φ nz]
  obtain ⟨s, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr cons
  clear cons
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun K _ φ _ ↦ by simp [PrimeSpectrum.ConstructibleSetData.toSet]⟩
  | insert C s _ ih =>
    obtain ⟨a, an, ca⟩ := basic C
    obtain ⟨b, bn, cb⟩ := ih
    refine ⟨a*b, mul_ne_zero an bn, fun K _ φ nz ↦ ?_⟩
    rw [map_mul, mul_ne_zero_iff] at nz
    have ins : (insert C s : PrimeSpectrum.ConstructibleSetData (P A)).toSet = C.toSet ∪ PrimeSpectrum.ConstructibleSetData.toSet s := by
      simp [PrimeSpectrum.ConstructibleSetData.toSet]
    rw [ins, closure_union, Set.preimage_union, ca K φ nz.1, cb K φ nz.2, Set.preimage_union, closure_union]

variable [IsNoetherianRing A]
local notation "aff" A:arg => Spec (.of (P A))
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ))

/-- The specialization agrees at every branch of the recursively formed
canonical tree on a single parameter open, simultaneously for all fields. -/
theorem schemeSupportCut_genericFibre (W : Set (aff A)) (cons : IsConstructible W) (d : ℕ) :
    ∃ h : A, h ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : A →+* K), φ h ≠ 0 →
      (schemeSupportCut W d).pull (sp φ) = schemeSupportCut ((sp φ) ⁻¹' W) d := by
  have closed (V : Set (aff A)) : IsConstructible (closure V) :=
    ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl).of_compl
  induction d generalizing W with
  | zero => exact ⟨1, one_ne_zero, fun _ _ _ _ ↦ rfl⟩
  | succ d ih =>
    let B := closure W \ W
    have cB : IsConstructible B := (closed W).sdiff cons
    obtain ⟨a, an, ca⟩ := constructibleClosure_genericFibre (n := n) W cons
    obtain ⟨b, bn, cb⟩ := constructibleClosure_genericFibre (n := n) B cB
    obtain ⟨c, cn, cc⟩ := ih (W ∩ closure B) (cons.inter (closed B))
    refine ⟨a*b*c, mul_ne_zero (mul_ne_zero an bn) cn, fun K _ φ nz ↦ ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at nz
    let f := sp φ
    have cw : f ⁻¹' closure W = closure (f ⁻¹' W) := ca K φ nz.1.1
    have delta : f ⁻¹' B = closure (f ⁻¹' W) \ f ⁻¹' W := by rw [show B = _ from rfl, Set.preimage_sdiff,cw]
    have cb' : f ⁻¹' closure B = closure (closure (f ⁻¹' W) \ f ⁻¹' W) := (cb K φ nz.1.2).trans (congrArg closure delta)
    have outer : f ⁻¹ᵁ schemeSupportExterior W = schemeSupportExterior (f ⁻¹' W) :=
      TopologicalSpace.Opens.ext (congrArg Set.compl cw)
    have inner : f ⁻¹ᵁ schemeSupportExterior B = schemeSupportExterior (closure (f ⁻¹' W) \ f ⁻¹' W) :=
      TopologicalSpace.Opens.ext (congrArg Set.compl cb')
    have tail := cc K φ nz.2
    change _ = schemeSupportCut (f ⁻¹' (W ∩ closure B)) d at tail
    rw [Set.preimage_inter, cb'] at tail
    exact congrArg₂ (fun O T ↦ OpenClosedCut.branch O .discard T) outer
      (congrArg₂ (fun O T ↦ OpenClosedCut.branch O .retain T) inner tail)

/-- Over all algebraically closed residue extensions on the same open,
the tree is the one used by the geometric phase, in its original coordinates. -/
theorem canonicalSupportCut_genericFibre (W : Set (aff A)) (cons : IsConstructible W) (d : ℕ) :
    ∃ h : A, h ≠ 0 ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : A →+* K), φ h ≠ 0 →
      ∀ S : Set (Vec K n), (∀ x, (sp φ) (CurveMarkedIdeal.parameterPoint (aeval x)) ∈ W ↔ x ∈ S) →
        (schemeSupportCut W d).pull (sp φ) = canonicalSupportCut K S d := by
  obtain ⟨h, hn, good⟩ := schemeSupportCut_genericFibre W cons d
  exact ⟨h, hn, fun K _ _ φ nz S pts ↦ (good K φ nz).trans
    (canonicalSupportCut_eq_scheme S _ ((sp φ).isConstructible_preimage cons) pts d).symm⟩

end DimensionGrowth.Fourier
