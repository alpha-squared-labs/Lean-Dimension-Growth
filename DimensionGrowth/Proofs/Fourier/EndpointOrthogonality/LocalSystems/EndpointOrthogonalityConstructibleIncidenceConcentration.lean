/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleIncidenceExcision

/-! Free-coordinate integration on an arbitrary open of an affine parameter
chart, with the original compactification, reductions and character. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
    (O : OpenClosedCut (Spec (.of (chartRing D)))) (C : TauCeti.Compactification (affineChartStructuralMap D f))
     (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "inc" => incidenceChart D (slopes)
local notation "incMap" => affineIncidenceInclusion D (slopes)
local notation "paramMap" => affineIncidenceParameterInclusion D (slopes)
local notation "phaseAt" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "towerAt" A:arg => fourierIntegralLevelDiagram (k := k) (phaseAt A)
local notation "masked" => (towerAt D) ⋙ (O.pull (freeChartProjection D f)).selector (Λ)
local notation "special" => ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
local notation "groups" j:arg d:arg => fourierCompactModuleFunctor j (Λ) d
local notation "orig" d:arg => (special).obj (limit ((masked) ⋙ groups C.j d))
local notation "incOpen" => O.pull (paramMap)
local notation "residual" => fourierIntegralLevelDiagram (k := k) (chartMap inc (E.scalarSlicePolynomial h l 0))

include odd nt in
/-- If the affine incidence scheme is empty, every absolute compact module
of the masked original phase vanishes, without restrictions on the open. -/
theorem constructibleChart_emptyIncidence [Subsingleton (chartRing inc)] (d : ℕ) : IsZero (orig d) := by
  let F := (masked) ⋙ arithmeticPullback incMap (ModuleCat.{0} (Λ))
  have empty : IsEmpty (affineFreeChart inc f) := inferInstanceAs (IsEmpty (PrimeSpectrum (Poly (chartRing inc) f)))
  have hz : ∀ a, IsZero (F.obj a) := fun a ↦ geometricStalks_conservative.isZero_iff.mpr (fun x ↦ (empty.false x).elim)
  let H := groups (incMap ≫ C.j).toImage d
  have z : IsZero (F ⋙ H) := (Functor.isZero_iff _).mpr (fun a ↦ H.map_isZero (hz a))
  exact ((special).map_isZero ((limit.isLimit _).isZero_pt z)).of_iso
    (E.constructibleChart_characterExcision h l D O C odd d ι ψ nt)

include odd nt in
/-- Integration of the actual constructibly masked free family vanishes in all
degrees below 2f. In the remaining degrees it is the compact cohomology
of the same selected incidence family's sole nonzero relative higher image. -/
theorem constructibleChart_shiftToTop [Nontrivial (chartRing inc)] :
    letI : Algebra Ω (chartRing inc) := ((chartMap inc).comp MvPolynomial.C).toAlgebra
    let proj := freeChartProjection inc f
    let selected := (towerAt inc) ⋙ ((incOpen).pull proj).selector (Λ)
    let relativeTop := selected ⋙ chartCompactHigherImage (freeSpaceLineModel Ω (chartRing inc) f) (Λ) (2*f)
    ∀ V : TauCeti.Compactification (Spec.algebraMap Ω (chartRing inc)),
      (∀ d < 2*f, IsZero (orig d)) ∧
        ∀ q : ℕ, Nonempty (orig (2*f+q) ≅ (special).obj (limit (relativeTop ⋙ groups V.j q))) := by
  let : Algebra Ω (chartRing inc) := ((chartMap inc).comp MvPolynomial.C).toAlgebra
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  intro proj selected relativeTop V
  let M := affineIncidenceCompactification D (slopes) C
  let cut := ((incOpen).pull proj).selector (Λ)
  let F := towerAt inc
  let g := Spec.algebraMap Ω (chartRing inc)
  let D₀ := freeSpaceLineModel Ω (chartRing inc) f
  have off (d : ℕ) (hd : d≠2*f) : IsZero (selected ⋙ chartCompactHigherImage D₀ (Λ) d) := by
    apply (Functor.isZero_iff _).mpr
    intro z
    exact parameterCut_compactHigher_zero proj D₀ (incOpen) (Λ) (F.obj z) (2^z.unop) (pow_pos (by decide) _)
      (fourierIntegralLevelDiagram_annihilator (k:=k) _ z.unop) d
      ((Functor.isZero_iff _).mp (E.closedIncidence_integralDiagram_off h l D d hd) z)
  obtain ⟨low,shift⟩ := absoluteParameterShift proj g D₀ V M selected
    (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,coefficientAnnihilator_map cut
      (fourierIntegralLevelDiagram_annihilator (k:=k) _ z.unop)⟩) properCurveBaseChange relativeTop (2*f) (Iso.refl _) off
  let e := parameterTreeSquare incMap (freeChartProjection D f) proj paramMap
    (affineIncidenceParameterSquare D (slopes)) O (Λ)
  let coord : (masked) ⋙ arithmeticPullback incMap (ModuleCat.{0} (Λ)) ≅ F ⋙ cut :=
    Functor.isoWhiskerLeft (towerAt D) e ≪≫ Functor.isoWhiskerRight (E.affineIncidencePhaseTower h l D) cut
  let exc (d : ℕ) : orig d ≅ (special).obj (limit (selected ⋙ groups M.j d)) :=
    E.constructibleChart_characterExcision h l D O C odd d ι ψ nt ≪≫
      (special).mapIso (lim.mapIso (Functor.isoWhiskerRight coord (groups M.j d)))
  exact ⟨fun d hd ↦ ((special).map_isZero ((limit.isLimit _).isZero_pt (low d hd))).of_iso (exc d),
    fun q ↦ ⟨exc _ ≪≫ (special).mapIso (lim.mapIso (shift q).some)⟩⟩

end DimensionGrowth.Endpoint
