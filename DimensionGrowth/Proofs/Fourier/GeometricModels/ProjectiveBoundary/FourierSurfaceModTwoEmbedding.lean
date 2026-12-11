/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceCutLinear
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopOriginalTrace

/-! A single mod-two coordinate on each marked component of the original
surface bounds its whole fourth compact cohomology. The one-dimensional
boundary is removed using its actual binary coefficients. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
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

/-- The degree-four group of the uncut original affine surface embeds into
one two-element group per top component on the same proper model. -/
theorem fourierSurfaceClosure_modTwoEmbedding
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin 2 → Poly (κ) n) (t : (J₀) → Fin 2) (g : (J₀) → Poly (κ) 2)
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P 2 N C.property.2.1 (y C) (t C) (g C))
    (trace : FourierFiniteEtaleAffineTrace (κ) 2 2 False) :
    letI := fourierAmbientRing_nontrivial (e := 1) dim
    letI := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
    Nonempty (moduleCohomology (fourierRegularIntegralSheaf (k := k) (r₀) M.base.j 1) 4 ↪ ((J₀) → ZMod 2)) := by
  let := fourierAmbientRing_nontrivial (e := 1) dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  let F := levelSheaf (r₀) (finiteEtale_fibre k (A₀) (r₀)).1 1
  let v (C : (J₀)) := fourierChartInClosure dim C (y C) (g C)
  have opn (C : (J₀)) : IsOpenImmersion (v C) :=
    ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let idCut := 𝟭 (Sheaf (V₀).smallEtaleTopology (m₀))
  let coords := fourierSurface_cutChartProduct dim y t g charts M.base.j M.base.p M.base.obj.ι_π idCut (fourierFiniteCut_id (V₀)) 1 0
  let H := sheafCompose M.base.Xbar.smallEtaleTopology (forget₂ (m₀) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ 4
  let e := H.mapIso (fourierCompactRestrictionIso M.base.j (modPow k 1) F)
  let onChart (C : (J₀)) := ((charts C).ambientTopLevel_modTwoEmbedding dim C.property M trace).some
  let embed (C : (J₀)) := by
    let pull := (fourierPullbackRestrictCoeff (modPow k 1) (v C)).app F
    let a := (extensionByZero (v C ≫ M.base.j) (Integral k) ⋙ H).mapIso pull
    let b := H.mapIso (fourierCompactRestrictionIso (v C ≫ M.base.j) (modPow k 1)
      ((arithmeticPullback (v C) (ModuleCat.{0} (Level k 1))).obj F))
    exact (a.addCommGroupIsoToAddEquiv.trans b.addCommGroupIsoToAddEquiv).toEquiv.toEmbedding.trans (onChart C)
  exact ⟨(e.symm.addCommGroupIsoToAddEquiv.trans coords).toEquiv.toEmbedding.trans
    ⟨fun x C ↦ embed C (x C),fun x x' eq ↦ funext fun C ↦ (embed C).injective (congrFun eq C)⟩⟩

end DimensionGrowth
