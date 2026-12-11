/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityManuscriptParameterMask
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineParameterModels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalChartGeometricModule
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityResidualChartGeometricModule
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointLocallyClosed

/-! Free-coordinate integration with separate displacements for the domain
and the polynomial. This permits independent cuts of both endpoint masks
while retaining the original shifted cubic in the character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (s h l : Vec k n) (pair : Bool)
    (size : ∃ b, complexity E.openSet b)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)

/-- The zero-section domain for the mask displacement, cut by the slopes
of the polynomial at its own displacement. -/
def displacedIncidence : Set (Vec (Alg k) (t+2)) :=
  {z | E.scalarZeroSection z ∈ E.originalScalarDomain s pair ∧ E.freeCoefficient h l z = 0}

omit [Fintype k] in
theorem displacedIncidence_self : E.displacedIncidence h h l pair = (E.reduced h l pair).domain 0 :=
  Set.ext fun z ↦ (E.reduced_domain_coefficient h l pair z).symm

include size in
omit [Fintype k] in
theorem displacedIncidence_constructible : ∃ c, complexity (E.displacedIncidence s h l pair) c := by
  obtain ⟨b,hb⟩ := E.scalarDomain_constructible s pair size
  let C : Chart (Alg k) (t+2) := ⟨List.ofFn (E.freeCoefficientPolynomial h l),[]⟩
  obtain ⟨d,hd⟩ := C.exists_bound
  have eq : E.displacedIncidence s h l pair =
      E.scalarZeroSection ⁻¹' E.originalScalarDomain s pair ∩ C.carrier := by
    ext z
    simp [displacedIncidence,C,Chart.carrier,funext_iff,E.freeCoefficientPolynomial_eval]
  rw [eq]
  exact ⟨_,(complexity_linearPullback E.scalarZeroSection hb).inter (Chart.complexity_carrier hd)⟩

omit [Fintype k] in
theorem scalarSection_locallyClosed (loc : LocallyClosedMask E.openSet) :
    LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain s pair) := by
  obtain ⟨X,Y,cX,cY,eq⟩ := E.originalScalarDomain_locallyClosed s pair loc
  let g := E.scalarZeroSection
  have pre {A : Set (Vec (Alg k) (2+n))} (c : algebraicSet A) : algebraicSet (g ⁻¹' A) :=
    EndpointOrthogonality.algebraicPullback c g fun P ↦ ⟨linearPullback g P,fun z ↦ eval_linearPullback g z P⟩
  exact ⟨_,_,pre cX,pre cY,congrArg (fun A ↦ g ⁻¹' A) eq⟩

def displacedOriginalCompactModule (i : ℕ) :=
  geometricPolynomialCompactModule (E.originalScalarDomain s pair) (geometric (E.originalScalarPolynomial h l))
    (E.scalarDomain_constructible s pair size) odd ι ψ i

def displacedReducedCompactModule (i : ℕ) :=
  geometricPolynomialCompactModule (E.displacedIncidence s h l pair) (E.scalarSlicePolynomial h l 0)
    (E.displacedIncidence_constructible s h l pair size) odd ι ψ i

local notation "orig" d:arg => E.displacedOriginalCompactModule s h l pair size odd ι ψ d
local notation "res" d:arg => E.displacedReducedCompactModule s h l pair size odd ι ψ d

include curves nt in
/-- A locally closed zero-section domain suffices for the full shift.
The displacements defining the mask and the polynomial are independent. -/
theorem displacedScalarCompactShift
    (loc : LocallyClosedMask (E.scalarZeroSection ⁻¹' E.originalScalarDomain s pair)) :
    (∀ d < 2*f, IsZero (orig d)) ∧ ∀ q, Nonempty (orig (2*f+q) ≅ res q) := by
  classical
  by_cases pt : (E.originalScalarDomain s pair).Nonempty
  · obtain ⟨A,B,cA,cB,eq⟩ := loc
    obtain ⟨D,O,den,ideal,points⟩ := locallyClosedParameterChart cA cB eq
    have dom (a : Vec (Alg k) f) (z) :
        E.scalarLift a z ∈ E.originalScalarDomain s pair ↔ z ∈ chartOpenPoints D O := by
      rw [points]
      exact (E.scalarLift_domain s l pair a z).trans (E.scalarLift_domain s l pair 0 z).symm
    have rem (z) : z ∈ E.displacedIncidence s h l pair ↔ z ∈ chartOpenPoints
        (incidenceChart D (E.freeCoefficientPolynomial h l))
        (affineIncidenceParameterInclusion D (E.freeCoefficientPolynomial h l) ⁻¹ᵁ O) := by
      rw [incidenceOpenPoints,points]
      simp [displacedIncidence,funext_iff,E.freeCoefficientPolynomial_eval]
    obtain ⟨x,hx⟩ := pt
    let y := E.scalarFrameEquiv.symm x
    let a : Vec (Alg k) f := front y
    let z : Vec (Alg k) (t+2) := back y
    have ex : E.scalarLift a z = x := (E.scalarFrameEquiv_append a z).symm.trans
      ((congrArg E.scalarFrameEquiv (show Fin.append a z = y from Fin.append_castAdd_natAdd)).trans (E.scalarFrameEquiv.apply_symm_apply x))
    have inO := (dom a z).mp (ex.symm ▸ hx)
    obtain ⟨φ,_,_⟩ := inO
    have : Nontrivial (chartRing D) := φ.domain_nontrivial
    have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
    let C := absoluteFreeChartModel D f
    let origComp d := (E.originalChart_displacedPolynomialModule s l pair D den ideal O dom size ⟨x,hx⟩ h C curves odd ι ψ d).some
    let Z := incidenceChart D (E.freeCoefficientPolynomial h l)
    let W := affineIncidenceParameterInclusion D (E.freeCoefficientPolynomial h l) ⁻¹ᵁ O
    have pts : chartOpenPoints Z W = E.displacedIncidence s h l pair := Set.ext (fun u ↦ (rem u).symm)
    cases subsingleton_or_nontrivial (chartRing Z) with
    | inl sub =>
      have zero (d) : IsZero (orig d) := (E.maskedChart_emptyIncidence h l D O C curves odd ι ψ nt d).of_iso (origComp d).symm
      have empty : ¬ (E.displacedIncidence s h l pair).Nonempty := by
        rintro ⟨u,hu⟩
        obtain ⟨ρ,_,_⟩ := (rem u).mp hu
        exact (not_nontrivial_iff_subsingleton.mpr sub) ρ.domain_nontrivial
      refine ⟨fun d _ ↦ zero d,fun q ↦ ?_⟩
      rw [displacedReducedCompactModule,geometricPolynomialCompactModule,dite_eq_right empty]
      exact ⟨(zero _).isoZero⟩
    | inr live =>
      let V := absoluteChartParameterModel Z
      obtain ⟨low,shift⟩ := E.maskedChart_characterShift h l D O C curves odd ι ψ nt V
      exact ⟨fun d hd ↦ (low d hd).of_iso (origComp d).symm,fun q ↦
        ⟨(origComp _).symm ≪≫ (shift q).some ≪≫
          (residualChart_geometricModule_all Z _ W den pts (E.scalarSlicePolynomial h l 0)
            (E.displacedIncidence_constructible s h l pair size) V curves odd ι ψ q).some⟩⟩

  · have empty : ¬ (E.displacedIncidence s h l pair).Nonempty :=
      fun ⟨z,hz⟩ ↦ pt ⟨E.scalarZeroSection z,hz.1⟩
    have zero (d) : IsZero (orig d) := by
      rw [displacedOriginalCompactModule,geometricPolynomialCompactModule,dite_eq_right pt]
      exact isZero_zero _
    refine ⟨fun d _ ↦ zero d,fun q ↦ ?_⟩
    rw [displacedReducedCompactModule,geometricPolynomialCompactModule,dite_eq_right empty]
    exact ⟨(zero _).isoZero⟩

end DimensionGrowth.Endpoint
