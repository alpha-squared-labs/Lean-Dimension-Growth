/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularTowerModTwo
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceModTwoEmbedding

/-! The given cut tower on a constructible surface specializes to zero
from the single mod-two trace injection on the smooth surface charts. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] [NeZero (2 : Alg k)] {n N : ℕ}
    {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = ↑(2:ℕ))
local notation "κ" => Alg k
local notation "A₀" => fourierComponentRing S
local notation "V₀" => Spec (.of (A₀))
local notation "m₀" => ModuleCat.{0} (Integral k)
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P
local notation "J₀" => {C | topComponent S C 2}

/-- For the original constructible surface, a mod-two injection at the
marked charts suffices for all nontrivial characters of the entire cut
tower on its given compactification. -/
theorem fourierSurfaceCutCompact_specialize_of_modTwoTrace
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin 2 → Poly (κ) n) (t : (J₀) → Fin 2) (g : (J₀) → Poly (κ) 2)
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P 2 N C.property.2.1 (y C) (t C) (g C))
    (D : Sheaf (V₀).smallEtaleTopology (m₀) ⥤ Sheaf (V₀).smallEtaleTopology (m₀))
    (cut : FourierFiniteCut D)
    (agrees : ∀ a : ℕ, let E := (fourierAmbientIntegralLevels (e := 1) dim P).obj ⟨a⟩
      let o := Sigma.desc (fun C : (J₀) ↦ fourierChartInClosure dim C (y C) (g C))
      Nonempty ((arithmeticPullback o (m₀)).obj (D.obj E) ≅ (arithmeticPullback o (m₀)).obj E))
    (large : 2^Nat.card (J₀) < ringChar k) (odd : ringChar k ≠ 2)
    (trace : FourierFiniteEtaleAffineTrace (κ) 2 2 False)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierAmbientCutCompactDiagram (P := P) (e := 1) dim M D 4))) := by
  let := fourierAmbientRing_nontrivial (e := 1) dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  let tower := fourierAmbientCutCompactDiagram (P := P) (e := 1) dim M D 4
  let emb := (fourierSurfaceClosure_modTwoEmbedding dim M y t g charts trace).some
  apply fourierRegularTower_specialize_of_modTwoEmbedding (r₀) M.base.j 4 tower _ emb
    (by simpa only [Nat.card_fun,Nat.card_zmod] using large) odd ι ψ nt
  intro a
  exact fourierSurfaceCompactModule_compareOnMarkedUnion dim y t g charts M.base.j M.base.p
    M.base.obj.ι_π D cut a (agrees a)

end DimensionGrowth
