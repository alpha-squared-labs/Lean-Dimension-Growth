/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityPivotParameterMasks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointLocallyClosed

/-! One open subscheme of the reduced affine closure represents a locally
closed parameter mask, with the same geometric points after the incidence cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ}

abbrev chartKernelPoint {A : Type} [CommRing A] (φ : A →+* K) : PrimeSpectrum A :=
  ⟨RingHom.ker φ,RingHom.ker_isPrime _⟩

/-- Geometric points in the specified scheme open of the actual chart ring. -/
def chartOpenPoints (C : Chart K n) (O : (Spec (.of (chartRing C))).Opens) : Set (Vec K n) :=
  {z | ∃ φ : chartRing C →+* K, φ.comp (chartMap C) = eval z ∧ chartKernelPoint φ ∈ O}

/-- A locally closed set is represented by a single scheme open of a chart
whose equations generate exactly the vanishing ideal of the set. -/
theorem locallyClosedParameterChart {S X Y : Set (Vec K n)}
    (hx : algebraicSet X) (hy : algebraicSet Y) (loc : S = X \ Y) :
    ∃ (C : Chart K n) (O : (Spec (.of (chartRing C))).Opens),
      C.inequations = [] ∧ chartEquations C = vanishingIdeal K S ∧ chartOpenPoints C O = S := by
  classical
  obtain ⟨G,gen⟩ := (vanishingIdeal K S).fg_of_isNoetherianRing
  let C : Chart K n := ⟨G.toList,[]⟩
  have eq : chartEquations C = vanishingIdeal K S := by simpa [chartEquations,C] using gen
  have car : C.carrier = MvPolynomial.zeroLocus K (vanishingIdeal K S) := by
    rw [←gen,zeroLocus_span]
    ext z
    simp [C,Chart.carrier,aeval_eq_eval]
  let O : (Spec (.of (chartRing C))).Opens :=
    ⨆ p : vanishingIdeal K Y, PrimeSpectrum.basicOpen (chartMap C p.1)
  have mem {z : Vec K n} (φ : chartRing C →+* K) (h : φ.comp (chartMap C) = eval z) :
      chartKernelPoint φ ∈ O ↔ z ∉ Y := by
    change (chartKernelPoint φ ∈ ⨆ p : vanishingIdeal K Y, PrimeSpectrum.basicOpen (chartMap C p.1)) ↔ _
    rw [TopologicalSpace.Opens.mem_iSup]
    conv_rhs => rw [←hy]
    constructor
    · rintro ⟨p,hp⟩ van
      exact hp ((DFunLike.congr_fun h p.1).trans (van p.1 p.2))
    · intro out
      by_contra! all
      apply out
      intro p hp
      by_contra nz
      apply all ⟨p,hp⟩
      change φ (chartMap C p) ≠ 0
      exact fun hzero ↦ nz ((DFunLike.congr_fun h p).symm.trans hzero)
  refine ⟨C,O,rfl,eq,Set.ext fun z ↦ ?_⟩
  constructor
  · rintro ⟨φ,h,inO⟩
    have hC := (chartMap_point_iff C z).mpr ⟨φ,h⟩
    rw [car] at hC
    have sub : S ⊆ X := loc ▸ Set.sdiff_subset
    rw [loc]
    exact ⟨hx ▸ zeroLocus_anti_mono (vanishingIdeal_anti_mono sub) hC,(mem φ h).mp inO⟩
  · intro hz
    obtain ⟨φ,h⟩ := chartMap_point C z (car ▸ zeroLocus_vanishingIdeal_le S hz)
    exact ⟨φ,h,(mem φ h).mpr ((loc ▸ hz : z ∈ X \ Y).2)⟩

/-- Passing to the schematic incidence and pulling back the same open
imposes precisely the simultaneous vanishing of the slopes at geometric points. -/
theorem incidenceOpenPoints (C : Chart K n) {f : ℕ} (v : Fin f → Poly K n)
    (O : (Spec (.of (chartRing C))).Opens) (z : Vec K n) :
    z ∈ chartOpenPoints (incidenceChart C v) (affineIncidenceParameterInclusion C v ⁻¹ᵁ O) ↔
      z ∈ chartOpenPoints C O ∧ ∀ i, eval z (v i) = 0 := by
  let b := chartClosedMap C (List.ofFn v)
  have coeffEq (p) : b (chartMap C p) = chartMap (incidenceChart C v) p := chartClosedMap_apply C _ p
  have evalBase (φ : chartRing (incidenceChart C v) →+* K) (h : φ.comp (chartMap (incidenceChart C v)) = eval z) :
      (φ.comp b).comp (chartMap C) = eval z := RingHom.ext fun p ↦ (congrArg φ (coeffEq p)).trans (DFunLike.congr_fun h p)
  constructor
  · rintro ⟨φ,h,hO⟩
    exact ⟨⟨φ.comp b,evalBase φ h,hO⟩,((incidenceChart_carrier C v z).mp
      ((chartMap_point_iff _ z).mpr ⟨φ,h⟩)).2⟩
  · rintro ⟨⟨ρ,hρ,hO⟩,van⟩
    obtain ⟨φ,h⟩ := chartMap_point (incidenceChart C v) z
      ((incidenceChart_carrier C v z).mpr ⟨(chartMap_point_iff C z).mpr ⟨ρ,hρ⟩,van⟩)
    have eq : φ.comp b = ρ := chartRing_hom_ext C (fun p ↦ DFunLike.congr_fun ((evalBase φ h).trans hρ.symm) p)
    exact ⟨φ,h,show chartKernelPoint (φ.comp b) ∈ O from eq ▸ hO⟩

end DimensionGrowth.EndpointOrthogonality
