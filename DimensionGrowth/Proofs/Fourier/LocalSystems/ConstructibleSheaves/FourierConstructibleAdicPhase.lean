/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicSpecialization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomainLevels
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! Apply one functor to all original coefficient reductions before compact
cohomology. Its finite groups and its nontrivial specialization are computed
using the same marked charts and the same proper model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n e N : ℕ} {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n}
  (dim : affineDim S = ↑(e+1))
local notation "κ" => Alg k
local notation "A₀" => fourierComponentRing S
local notation "V₀" => Spec (.of (A₀))
local notation "m₀" => ModuleCat.{0} (Integral k)
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P
local notation "J₀" => {C | topComponent S C (e+1)}

/-- The original affine phase and its actual reductions on the possibly
reducible affine closure, as one diagram over the integral group ring. -/
abbrev fourierAmbientIntegralLevels (P : Poly (Alg k) n) :
    ℕᵒᵖ ⥤ Sheaf (V₀).smallEtaleTopology (m₀) :=
  letI := fourierAmbientRing_nontrivial dim
  letI := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (vanishingIdeal (κ) S) P)

/-- The actual tower maps are the maps of the single cut functor on the
original coefficient reductions, followed by compact cohomology. -/
abbrev fourierAmbientCutCompactDiagram (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (D : Sheaf (V₀).smallEtaleTopology (m₀) ⥤ Sheaf (V₀).smallEtaleTopology (m₀)) (d : ℕ) :=
  fourierAmbientIntegralLevels dim P ⋙ D ⋙ fourierCompactModuleFunctor M.base.j (Integral k) d

theorem fourierAmbientCutCompact_phaseTop
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin (e+1) → Poly (κ) n) (t : (J₀) → Fin (e+1)) (g : (J₀) → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    (actual : ∀ C, FourierAmbientChartCohomology (P := P) (y := y C) (g := g C) dim C.property M)
    (D : Sheaf (V₀).smallEtaleTopology (m₀) ⥤ Sheaf (V₀).smallEtaleTopology (m₀)) [D.Additive]
    (agrees : ∀ a : ℕ, ∀ C, let E := (fourierAmbientIntegralLevels dim P).obj ⟨a⟩
      let res := arithmeticPullback (fourierChartInClosure dim C (y C) (g C)) (m₀)
      Nonempty (res.obj (D.obj E) ≅ res.obj E))
    (large : 2^Nat.card (J₀) < ringChar k) (bound : FourierFiniteTypeDimensionBound (κ) e)
    (degree : FourierStacksExtTopDegree (κ) (e+1)) :
    let tower := fourierAmbientCutCompactDiagram (P := P) dim M D (2*(e+1))
    (∀ a : ℕ, Nonempty (tower.obj ⟨a⟩ ≃+ ((J₀) → ZMod (2^a)))) ∧
    ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
      IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit tower)) := by
  let := fourierAmbientRing_nontrivial dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  let E := fourierAmbientIntegralLevels dim P
  let tower := fourierAmbientCutCompactDiagram (P := P) dim M D (2*(e+1))
  have groups (a : ℕ) : Nonempty (tower.obj ⟨a⟩ ≃+ ((J₀) → ZMod (2^a))) := by
    have ann : (2^a : ℕ) • 𝟙 (E.obj ⟨a⟩) = 0 := fourierIntegralLevelDiagram_annihilator (k := k) (r₀) a
    have cmp := fourierCompactCompare_of_chartAnnihilator dim y t g charts M.base.j M.base.p bound
      (D.obj (E.obj ⟨a⟩)) (E.obj ⟨a⟩) (agrees a) (2^a) (pow_pos (by decide) a)
      (coefficientAnnihilator_map D ann) ann (2*e) le_rfl
    rw [← Nat.mul_succ] at cmp
    let base := fourierIntegralRegularLevelCompact (k := k) (r₀) M.base.j a (2*(e+1))
    have finite := (fourierAmbientClosure_phaseTop dim M y t g charts actual bound degree large).1 a
    exact ⟨cmp.some.trans (base.trans finite.some)⟩
  exact ⟨groups,fourierIntegralTower_specialize tower groups large⟩

end DimensionGrowth
