/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineCharacterExcision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineIncidenceTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenFreeSpaceShift

/-! The compact shift for the entire original affine parameter chart with all
its free coordinates, on independently prescribed proper models. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)] (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (curves : ProperBaseChangeOverAlgClosed.{0,0}) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "cZ" => affineIncidenceInclusion D (E.freeCoefficientPolynomial h l)
local notation "phase" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "T" A:arg => fourierIntegralLevelDiagram (k := k) (phase A)
local notation "χ" => ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
local notation "H" j:arg d:arg => fourierCompactModuleFunctor j (Λ) d
local notation "orig" d:arg => (χ).obj (limit ((T D) ⋙ H C.j d))
local notation "residual" => fourierIntegralLevelDiagram (k := k) (chartMap (Z) (E.scalarSlicePolynomial h l 0))

include curves odd nt in
/-- Empty incidence kills the original affine chart in *every* degree for
any nontrivial character. This includes nilpotent degenerations of the chart. -/
theorem affineChart_emptyIncidence [Subsingleton (chartRing (Z))] (d : ℕ) : IsZero (orig d) := by
  let F := (T D) ⋙ arithmeticPullback (cZ) (ModuleCat.{0} (Λ))
  have empty : IsEmpty (affineFreeChart (Z) f) := inferInstanceAs (IsEmpty (PrimeSpectrum (Poly (chartRing (Z)) f)))
  have zero : ∀ a, IsZero (F.obj a) := fun a ↦ geometricStalks_conservative.isZero_iff.mpr (fun x ↦ (empty.false x).elim)
  let G := H ((cZ) ≫ C.j).toImage d
  have z : IsZero (F ⋙ G) := (Functor.isZero_iff _).mpr (fun a ↦ G.map_isZero (zero a))
  exact ((χ).map_isZero ((limit.isLimit _).isZero_pt z)).of_iso (E.affineChart_characterExcision h l D C curves odd d ι ψ nt)

include curves odd nt in
/-- On a whole nonempty affine parameter chart with nonempty incidence,
the original compact module vanishes below twice the free dimension and
agrees above that threshold with the residual phase on the incidence scheme. -/
theorem affineChart_characterShift [Nontrivial (chartRing (Z))] :
    letI : Algebra Ω (chartRing (Z)) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ∀ V : TauCeti.Compactification (Spec.algebraMap Ω (chartRing (Z))),
      (∀ d < 2*f, IsZero (orig d)) ∧
        ∀ q : ℕ, Nonempty (orig (2*f+q) ≅ (χ).obj (limit ((residual) ⋙ H V.j q))) := by
  let : Algebra Ω (chartRing (Z)) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  intro V
  let M := affineIncidenceCompactification D (E.freeCoefficientPolynomial h l) C
  obtain ⟨low,shift⟩ := E.closedIncidence_chosenShift_of_curveBaseChange h l D curves V M
  let cut (d : ℕ) : orig d ≅ (χ).obj (limit ((T (Z)) ⋙ H M.j d)) :=
    E.affineChart_characterExcision h l D C curves odd d ι ψ nt ≪≫
      (χ).mapIso (lim.mapIso (Functor.isoWhiskerRight (E.affineIncidencePhaseTower h l D) (H M.j d)))
  exact ⟨fun d hd ↦ ((χ).map_isZero ((limit.isLimit _).isZero_pt (low d hd))).of_iso (cut d),
    fun q ↦ ⟨cut _ ≪≫ (χ).mapIso (lim.mapIso (shift q).some)⟩⟩

end DimensionGrowth.Endpoint
