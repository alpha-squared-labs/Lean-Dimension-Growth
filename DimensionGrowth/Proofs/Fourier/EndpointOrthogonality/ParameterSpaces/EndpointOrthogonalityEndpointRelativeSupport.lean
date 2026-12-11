/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeCompactLocalization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeEndpointPhase
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeChartCompactification

/-! Relative compact images for actual endpoint characters and ordered coefficient
opens on the masked parameter chart. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections ArtinSchreierTwist
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
  (D : Chart (Alg k) (t+2))

abbrev freeChartProjection (f : ℕ) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : chartRing D →+* Poly (chartRing D) f))

/-- A compactification over the masked parameter scheme with one relative projective line per free coordinate. -/
abbrev freeChartCompactification (f : ℕ) : TauCeti.Compactification (freeChartProjection D f) :=
  polynomialSpaceCompactification (chartRing D) f

/-- The pullback to the free-coordinate total space of the `i`th principal coefficient open. -/
def freeChartOpen (i : Fin f) : (Spec (.of (Poly (chartRing D) f))).Opens :=
  PrimeSpectrum.basicOpen (C (chartMap D (E.freeCoefficientPolynomial h l i)) : Poly (chartRing D) f)

variable (T : TauCeti.Compactification (freeChartProjection D f))

def compactPivotOpens : List T.Xbar.Opens := List.ofFn (fun i ↦ T.j ''ᵁ (E.freeChartOpen h l D i))

variable {Ω : Type} [Field Ω] (ρ : Poly (chartRing D) f →+* Ω)
local notation "s" => Spec.map (CommRingCat.ofHom ρ)

/-- Membership at a geometric point is detected by the actual coefficient in its residue field. -/
theorem freeChartOpen_point (i : Fin f) :
    s default ∈ E.freeChartOpen h l D i ↔ ρ (C (chartMap D (E.freeCoefficientPolynomial h l i))) ≠ 0 := by
  let x : PrimeSpectrum Ω := (default : Spec (.of Ω))
  change ρ _ ∉ x.asIdeal ↔ _
  rw [Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot]

variable [IsSepClosed Ω]
variable (Λ : Type) [CommRing Λ] [Fintype k] [Nontrivial (chartRing D)]
@[implicit_reducible] def chartCoefficientAlgebra : Algebra k (chartRing D) :=
  (((chartMap D).comp C).comp (algebraMap k (Alg k))).toAlgebra
attribute [local instance] chartCoefficientAlgebra

/-- The additive-character sheaf of the original endpoint phase, retaining every free variable. -/
def freeChartCharacter (ψ : AddChar k Λ) :=
  let P := MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l)
  characterSheaf P (finiteEtale_fibre k _ P).1 ψ

variable (ψ : AddChar k Λ)
local notation "F" => E.freeChartCharacter h l D Λ ψ
local notation "G" => (extensionByZero T.j Λ).obj F
local notation "us" => E.compactPivotOpens h l D T

/-- The boundary quotient agrees with the original compact coefficients on the incidence locus. -/
theorem incidenceQuotient_stalkIso
    (zero : ∀ i, ρ (C (chartMap D (E.freeCoefficientPolynomial h l i))) = 0) :
    IsIso ((Scheme.pointSmallEtale (s ≫ T.j)).sheafFiber.map (pivotQuotient Λ us G)) := by
  apply pivotQuotient_stalkIso
  intro V hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  change T.j (s default) ∉ T.j ''ᵁ (E.freeChartOpen h l D i)
  simpa [E.freeChartOpen_point h l D ρ i] using zero i

/-- The boundary quotient has zero stalk wherever an actual free coefficient is nonzero. -/
theorem incidenceQuotient_stalkZero
    (nz : ∃ i, ρ (C (chartMap D (E.freeCoefficientPolynomial h l i))) ≠ 0) :
    IsZero ((Scheme.pointSmallEtale (s ≫ T.j)).sheafFiber.obj (pivotBoundary Λ us G)) := by
  apply pivotBoundary_stalkZero
  obtain ⟨i, hi⟩ := nz
  refine ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
  change T.j (s default) ∈ T.j ''ᵁ (E.freeChartOpen h l D i)
  simpa only [Scheme.Hom.apply_mem_image_iff, E.freeChartOpen_point h l D ρ i] using hi

/-- The incidence quotient map itself is already an isomorphism on charts where all
free coefficients vanish in the coordinate ring, including nilpotent base rings. -/
theorem incidenceQuotient_isIso_of_zero
    (zero : ∀ i, chartMap D (E.freeCoefficientPolynomial h l i) = 0) : IsIso (pivotQuotient Λ us G) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' T.Xbar).jointlyReflectIsomorphisms
    (ModuleCat.{0} Λ)).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  apply pivotQuotient_stalkIso
  intro V hv hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨y,hy,_⟩ := hx
  have hm : (C (chartMap D (E.freeCoefficientPolynomial h l i)) : Poly (chartRing D) f) ∉
      (y : PrimeSpectrum (Poly (chartRing D) f)).asIdeal := hy
  simp [zero i] at hm

/-- On a pivot chart the incidence quotient of the actual compact character is the zero sheaf. -/
theorem incidenceQuotient_isZero_of_unit
    (unit : ∃ i, IsUnit (chartMap D (E.freeCoefficientPolynomial h l i))) : IsZero (pivotBoundary Λ us G) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' T.Xbar).jointlyReflectIsomorphisms
    (ModuleCat.{0} Λ)).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  let q := geometricPoint x
  change IsZero ((Scheme.pointSmallEtale q).sheafFiber.obj _)
  by_cases interior : q default ∈ Set.range T.j
  · obtain ⟨y, hy⟩ := interior
    obtain ⟨i, hu⟩ := unit
    apply pivotBoundary_stalkZero
    refine ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, y, ?_, hy⟩
    exact Ideal.notMem_of_isUnit (y : PrimeSpectrum (Poly (chartRing D) f)).asIdeal
      (hu.map (C : chartRing D →+* Poly (chartRing D) f))
  · exact pivotBoundary_preserves_stalkZero Λ q us G (extensionByZero_geometricBoundary T.j F q interior)

/-- Vanishing on the ordered pivot strata identifies the relative compact image with the
relative image of its incidence quotient. -/
def freeChartCompactImageIso (vanish : pivotVanishing T.p Λ us G) :
    (relativeCompactImage T.p Λ T.j).obj F ≅ (relativeImage T.p Λ).obj (pivotBoundary Λ us G) :=
  have := pivotQuotient_relativeIso T.p Λ us G vanish
  asIso ((relativeImage T.p Λ).map (pivotQuotient Λ us G))

/-- The same comparison in a single degree requires open vanishing in only two adjacent degrees. -/
def freeChartCompactDegreeIso (d : ℤ) (vanish : pivotDegreeVanishing T.p Λ d us G) :
    (relativeDegree T.p Λ d).obj G ≅ (relativeDegree T.p Λ d).obj (pivotBoundary Λ us G) :=
  have := pivotQuotient_relativeDegreeIso T.p Λ d us G vanish
  asIso ((relativeDegree T.p Λ d).map (pivotQuotient Λ us G))

end DimensionGrowth.Endpoint
