/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalIncidenceResidualProjection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartOpenReducedClosure
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalCutSupport

/-! On a schematic incidence chart the restricted original selector and
the independent reduced selector have the same scheme-point support. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Topology MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne CurveMarkedIdeal FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b) (D : Chart (Alg k) (t+2))
local notation "Ω" => Alg k
local notation "T" => E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair
local notation "S" => (E.reduced h l pair).domain 0
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "sp" x:arg => Spec.map (CommRingCat.ofHom x)
local notation "orig" => canonicalSupportCut Ω (T) (2+n+1)
local notation "red" => canonicalSupportCut Ω (S) (t+2+1)
local notation "aZ" => sp (chartMap (Z))
local notation "aD" => sp (chartMap D)
local notation "inc" => affineIncidenceParameterInclusion D (E.freeCoefficientPolynomial h l)

include size in
/-- This agreement on all primes does not identify the selectors as
sheaf functors, since the same support can have different retained layers. -/
theorem incidenceCut_support_eq :
    (((orig).pull (aD)).pull (inc)).support = ((red).pull (aZ)).support := by
  have fac : (inc) ≫ (aD) = (aZ) := by
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (chartClosedMap_apply D _)))
  rw [OpenClosedCut.pull_comp,fac,OpenClosedCut.support_pull,OpenClosedCut.support_pull]
  let : Algebra Ω (chartRing (Z)) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  have ft : ((chartMap (Z)).comp MvPolynomial.C).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (chartParameter_locallyOfFiniteType (Z))
  let : Algebra.FiniteType Ω (chartRing (Z)) := RingHom.finiteType_algebraMap.mp ft
  have points (v : Vec Ω (t+2)) (on : v ∈ (Z).carrier) :
      parameterPoint (aeval v) ∈ (orig).support ↔ parameterPoint (aeval v) ∈ (red).support := by
    have lifts := E.scalarParameterProjection_point (0 : Vec Ω f) v
    have horig : parameterPoint (aeval v) ∈ (orig).support ↔ E.scalarZeroSection v ∈ E.originalScalarDomain h pair := by
      rw [←lifts]
      change parameterPoint (aeval (E.scalarLift 0 v)) ∈ E.scalarParameterProjection ⁻¹' (orig).support ↔ _
      rw [←OpenClosedCut.support_pull,E.scalarParameterProjection_canonicalCut h pair size,canonicalSupportCut_coordinate,
        supportLayerRemainder_exhausts _ (E.scalarDomain_constructible h pair size)]
      simp
      rfl
    rw [horig,canonicalSupportCut_coordinate,supportLayerRemainder_exhausts _ (E.reducedDomain_constructible h l pair size)]
    simp only [Set.mem_empty_iff_false,not_false_eq_true,and_true,E.reduced_domain_coefficient]
    have vanish := ((incidenceChart_carrier ..).mp on).2
    have zero : E.freeCoefficient h l v = 0 := funext fun i ↦ (E.freeCoefficientPolynomial_eval h l i v).symm.trans (vanish i)
    simp [zero]
    rfl
  have compare (a : chartRing (Z) →ₐ[Ω] Ω) :
      (aZ) (parameterPoint a) ∈ (orig).support ↔ (aZ) (parameterPoint a) ∈ (red).support := by
    let z : Vec Ω (t+2) := fun j ↦ a (chartMap (Z) (X j))
    have ev : a.toRingHom.comp (chartMap (Z)) = eval z := by
      apply MvPolynomial.ringHom_ext
      · intro r; exact (a.commutes r).trans (eval_C _).symm
      · intro j; exact (eval_X (f := z) j).symm
    have eq : (aZ) (parameterPoint a) = parameterPoint (aeval z) := by
      apply PrimeSpectrum.ext
      ext p
      change a (chartMap (Z) p) = 0 ↔ eval z p = 0
      rw [show a (chartMap (Z) p) = eval z p from DFunLike.congr_fun ev p]
    rw [eq]
    exact points z ((chartMap_point_iff _ _).mpr ⟨a.toRingHom,ev⟩)
  have included (U V : Set (Spec (.of (Poly Ω (t+2))))) (hu : IsConstructible U) (hv : IsConstructible V)
      (imp : ∀ a : chartRing (Z) →ₐ[Ω] Ω, (aZ) (parameterPoint a) ∈ U → (aZ) (parameterPoint a) ∈ V) :
      (aZ) ⁻¹' U ⊆ (aZ) ⁻¹' V := by
    intro p hp
    by_contra off
    let W := (aZ) ⁻¹' (U \ V)
    have cw : IsConstructible W := (aZ).isConstructible_preimage (hu.sdiff hv)
    obtain ⟨a,ha,_⟩ := (parameterPoint_mem_comap_image_iff (Algebra.ofId Ω (chartRing (Z))) W cw
      (AlgHom.id Ω Ω)).mp ⟨p,⟨hp,off⟩,Subsingleton.elim _ _⟩
    exact ha.2 (imp a ha.1)
  exact (included _ _ (cut_constructible _) (cut_constructible _) (fun a ↦ (compare a).mp)).antisymm
    (included _ _ (cut_constructible _) (cut_constructible _) (fun a ↦ (compare a).mpr))

end DimensionGrowth.Endpoint
