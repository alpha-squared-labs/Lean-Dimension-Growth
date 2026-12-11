/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceChartCohomology

/-! Over the original integral group ring, the cut and uncut surface
phase have isomorphic compact modules at every binary precision whenever
their restrictions to the union of the marked components agree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

theorem fourierFiniteCut_id {R : Type} [CommRing R] (V : Scheme.{0}) :
    FourierFiniteCut (𝟭 (Sheaf V.smallEtaleTopology (ModuleCat.{0} R))) :=
  ⟨∅,fun _ _ ↦ .inl (fun _ ↦ ⟨Iso.refl _⟩)⟩

variable {k : Type} [Field k] [Fintype k] [NeZero (2:Alg k)] {n N : ℕ}
    {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n}
local notation "J₀" => {C | topComponent S C 2}
local notation "V" => Spec (.of (fourierComponentRing S))
local notation "M" => ModuleCat.{0} (Integral k)
local notation "Sh" => Sheaf (V).smallEtaleTopology M

/-- A fixed constructible cut can be removed from the actual fourth
compact group as an integral group-ring module, including for a
singular, reducible one-dimensional complement. -/
theorem fourierSurfaceCompactModule_compareOnMarkedUnion (dim : affineDim S = ↑(2:ℕ))
    (y : (J₀) → Fin 2 → Poly (Alg k) n) (t : (J₀) → Fin 2) (g : (J₀) → Poly (Alg k) 2)
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P 2 N C.property.2.1 (y C) (t C) (g C))
    {X : Scheme.{0}} (j : (V) ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of (Alg k))) [IsProper f]
    (over : j ≫ f=Spec.algebraMap (Alg k) (fourierComponentRing S)) (L : (Sh) ⥤ (Sh))
    (cut : FourierFiniteCut L) (a : ℕ)
    (agrees : let E := (fourierAmbientIntegralLevels (e:=1) dim P).obj ⟨a⟩
      let o := Sigma.desc (fun C : (J₀) ↦ fourierChartInClosure dim C (y C) (g C))
      Nonempty ((arithmeticPullback o M).obj (L.obj E) ≅ (arithmeticPullback o M).obj E)) :
    let E := (fourierAmbientIntegralLevels (e:=1) dim P).obj ⟨a⟩
    Nonempty ((fourierCompactModuleFunctor j (Integral k) 4).obj (L.obj E) ≅
      (fourierCompactModuleFunctor j (Integral k) 4).obj E) := by
  let v (C : (J₀)) := fourierChartInClosure dim C (y C) (g C)
  have iv (C : (J₀)) : IsOpenImmersion (v C) :=
    ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let o := Sigma.desc v
  have : IsOpenImmersion o := isOpenImmersion_sigmaDesc _ v (fourierChartInClosure_disjoint dim y t g charts)
  let G := fourierSurface_cutMarkedUnion dim y t g charts j f over L cut a 0
  let E := fourierSurface_cutMarkedUnion dim y t g charts j f over (𝟭 (Sh)) (fourierFiniteCut_id (V)) a 0
  exact ⟨G ≪≫ (fourierCompactModuleFunctor (o ≫ j) (Integral k) 4).mapIso agrees.some ≪≫ E.symm⟩

end DimensionGrowth
