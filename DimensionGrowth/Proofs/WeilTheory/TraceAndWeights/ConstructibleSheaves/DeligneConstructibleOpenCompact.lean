/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUnitInterior
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalCompact
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalCompact

/-! A locally closed signed phase is computed on its entire geometric
open in the reduced closure, including nonaffine opens. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open EtaleCompactSections FourierConstructibleCurve EndpointOrthogonality BettiPhaseGraph KummerSign EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "B" => U.unitChart
local notation "loc" => algebraMap (fourierComponentRing S) (B)
local notation "e" => interiorToUnitInteriorIso M U nz

/-- The Kummer twist and its coefficient transitions live on the additive
interior scheme, with the same map to the original reduced closure. -/
@[no_expose] def locallyClosedSignedCompactIso (op : IsOpen M.locus)
    (C : TauCeti.Compactification (U.unitChartInterior.ι ≫ Spec.algebraMap Ω (B)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    letI := U.unitChart_nontrivial nz
    letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
    M.signCompactModule U nz odd ι ψ d ≅ (ModuleCat.extendScalars (specialize k ι ψ)).obj (limit
      (signedTower (k := k) (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz) ⋙
       arithmeticPullback ((e).hom ≫ U.unitChartInterior.ι) (ModuleCat.{0} (Λ)) ⋙
       fourierCompactModuleFunctor ((e).hom ≫ C.j) (Λ) d)) := by
  letI := U.unitChart_nontrivial nz
  letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  have openUnit : IsOpen U.unitChartLocus :=
    ((locus_eq_of_same_support M U) ▸ op).preimage (Spec.algebraMap (fourierComponentRing S) (B)).continuous
  let cmp := compactLocalizationTower U.unitChartInterior (e) _ rfl C.j
    (signedTower (k := k) (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz)) d
  exact M.signCompactOpenModel U nz odd openUnit C ι ψ d ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso cmp)

end DimensionGrowth.ConstructiblePhaseModel
