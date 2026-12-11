/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedGraphFibreCompact
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedPhaseGraphRank
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedGraphParameterLabels

/-! A comparison with the original phase compact group on each parameter
point, using its actual algebraic joint graph in the cartesian marked chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier
open KummerSign ArtinSchreierTwist.FiniteCoefficients Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n p b : ℕ} (A : Phase k p n) (size : A.bounded b)
    (z : Vec (Alg k) p) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {R : Type} [CommRing R] [Algebra k R]
    [Nontrivial (markedChartRing R ((1 : Fin 2).natAdd n))] (e : R →ₐ[k] Alg k)
    (T : OpenClosedCut (Spec (.of (Poly R (n+2)))))
    (cut : T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin (n+2)) e.toRingHom))) =
        canonicalSupportCut (Alg k) (graph (A.domain z) (A.value z) (A.unit z)) ((n+2)+1))
local notation "Ω" => Alg k
local notation "last₀" => ((0 : Fin 2).natAdd n)
local notation "last₁" => ((1 : Fin 2).natAdd n)
local notation "chart" => markedChartRing R (last₁)
local notation "coord" i:arg => algebraMap (Poly R (n+2)) (chart) (X i)
local notation "π" => markedChartStructure R (last₁)
local notation "tr" => T.pull (markedChartOpen R (last₁))
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "up" => ModuleCat.uliftFunctor.{1,0} Coeff
variable (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R)))
local notation "Y" => (⟨Spec (.of R),hR⟩ : B.Scheme)
variable (j : CompactificationOf (Over.mk (markedChartStructure R ((1 : Fin 2).natAdd n))))
    (et : Algebra.Etale (markedChartRing R ((1 : Fin 2).natAdd n)) (Cover
      (algebraMap (Poly R (n+2)) (markedChartRing R ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n))))) (i : ℕ)

include cut in
/-- The fibre-comparison field of the lissity certificate for a genuine
bounded graph family follows from the specialised tree equality alone. -/
theorem originalGraphFibreComparison (seed : EtaleData) :
    Nonempty (selectedOrderFibreModule (coord (last₀)) (coord (last₁)) (tr) ι ψ et B (Y) (π) j i
      ⟨Alg k,sp e.toRingHom⟩ ≅ (up).obj (originalPhaseCompactModule A size odd ι ψ z i)) := by
  let S := graph (A.domain z) (A.value z) (A.unit z)
  let x : GeometricPoint (Spec (.of R)) := ⟨Alg k,sp e.toRingHom⟩
  let w := (x.map (𝟙 (Spec (.of R)))).hom
  have ew : w = sp e.toRingHom := Category.comp_id _
  let t := pullback.fst (π) w
  let f := pullback.snd (π) w
  let original := IsPullback.of_hasPullback (π) w
  have sq : IsPullback t f (π) (sp e.toRingHom) := ew ▸ original
  have fs := A.geometricFibre_bounded size z
  let cx : ∃ d, complexity S d := ⟨_,complexity_nullary (A.geometricFibre z) fs⟩
  let nz := unit_nonzero (A.geometricFibre z) fs
  let iso := markedGraphFibreCompactIso S (last₀) (last₁) e T cut cx nz odd et ι ψ t f sq (j.baseChange original) i
  exact ⟨iso ≪≫ (up).mapIso (originalPhaseCompactModule_graphIso A size odd seed ι ψ z i).some.symm⟩

end DimensionGrowth.Fourier
