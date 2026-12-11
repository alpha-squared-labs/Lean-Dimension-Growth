/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedPivotExcision

/-! Free-coordinate integration on an arbitrary open of an affine parameter
chart, with the original compactification, reductions and character. -/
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
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
    (O : (Spec (.of (chartRing D))).Opens) (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (curves : ProperBaseChangeOverAlgClosed.{0,0}) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "inc" => incidenceChart D (slopes)
local notation "incMap" => affineIncidenceInclusion D (slopes)
local notation "paramMap" => affineIncidenceParameterInclusion D (slopes)
local notation "phaseAt" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "towerAt" A:arg => fourierIntegralLevelDiagram (k := k) (phaseAt A)
local notation "masked" => (towerAt D) ⋙ parameterOpenCut (freeChartProjection D f ⁻¹ᵁ O) (Λ)
local notation "special" => ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
local notation "groups" j:arg d:arg => fourierCompactModuleFunctor j (Λ) d
local notation "orig" d:arg => (special).obj (limit ((masked) ⋙ groups C.j d))
local notation "incOpen" => paramMap ⁻¹ᵁ O
local notation "residual" => fourierIntegralLevelDiagram (k := k) (chartMap inc (E.scalarSlicePolynomial h l 0))

include curves odd nt in
/-- If the affine incidence scheme is empty, every absolute compact module
of the masked original phase vanishes, without restrictions on the open. -/
theorem maskedChart_emptyIncidence [Subsingleton (chartRing inc)] (d : ℕ) : IsZero (orig d) := by
  let F := (masked) ⋙ arithmeticPullback incMap (ModuleCat.{0} (Λ))
  have empty : IsEmpty (affineFreeChart inc f) := inferInstanceAs (IsEmpty (PrimeSpectrum (Poly (chartRing inc) f)))
  have hz : ∀ a, IsZero (F.obj a) := fun a ↦ geometricStalks_conservative.isZero_iff.mpr (fun x ↦ (empty.false x).elim)
  let H := groups (incMap ≫ C.j).toImage d
  have z : IsZero (F ⋙ H) := (Functor.isZero_iff _).mpr (fun a ↦ H.map_isZero (hz a))
  exact ((special).map_isZero ((limit.isLimit _).isZero_pt z)).of_iso
    (E.maskedChart_characterExcision h l D O C curves odd d ι ψ nt)

include curves odd nt in
/-- After inverse limit and any prescribed nontrivial character, the original
phase on the whole open mask has zero compact modules below twice the free
dimension and the residual compact modules in shifted degrees. -/
theorem maskedChart_characterShift [Nontrivial (chartRing inc)] :
    letI : Algebra Ω (chartRing inc) := ((chartMap inc).comp MvPolynomial.C).toAlgebra
    ∀ V : TauCeti.Compactification (Spec.algebraMap Ω (chartRing inc)),
      (∀ d < 2*f, IsZero (orig d)) ∧
        ∀ q : ℕ, Nonempty (orig (2*f+q) ≅ (special).obj (limit
          (((residual) ⋙ parameterOpenCut incOpen (Λ)) ⋙ groups V.j q))) := by
  let : Algebra Ω (chartRing inc) := ((chartMap inc).comp MvPolynomial.C).toAlgebra
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  intro V
  let M := affineIncidenceCompactification D (slopes) C
  let proj := freeChartProjection inc f
  let cut := parameterOpenCut (proj ⁻¹ᵁ incOpen) (Λ)
  let F := towerAt inc
  let g := Spec.algebraMap Ω (chartRing inc)
  let D₀ := freeSpaceLineModel Ω (chartRing inc) f
  obtain ⟨low,shift⟩ := maskedParameterShift proj g D₀ V M F (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) _ z.unop⟩) curves incOpen (residual) (2*f)
    (E.closedIncidence_topSheafTower h l D) (E.closedIncidence_integralDiagram_off h l D)
  let e := pullbackFreeParameterCut incMap (freeChartProjection D f) proj paramMap
    (affineIncidenceParameterSquare D (slopes)) O (Λ)
  let coord : (masked) ⋙ arithmeticPullback incMap (ModuleCat.{0} (Λ)) ≅ F ⋙ cut :=
    Functor.isoWhiskerLeft (towerAt D) e ≪≫ Functor.isoWhiskerRight (E.affineIncidencePhaseTower h l D) cut
  let exc (d : ℕ) : orig d ≅ (special).obj (limit ((F ⋙ cut) ⋙ groups M.j d)) :=
    E.maskedChart_characterExcision h l D O C curves odd d ι ψ nt ≪≫
      (special).mapIso (lim.mapIso (Functor.isoWhiskerRight coord (groups M.j d)))
  exact ⟨fun d hd ↦ ((special).map_isZero ((limit.isLimit _).isZero_pt (low d hd))).of_iso (exc d),
    fun q ↦ ⟨exc _ ≪≫ (special).mapIso (lim.mapIso (shift q).some)⟩⟩

end DimensionGrowth.Endpoint
