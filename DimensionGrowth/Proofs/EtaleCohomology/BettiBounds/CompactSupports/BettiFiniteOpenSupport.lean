/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerDoubleLift
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialCompactModule
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Coordinates for the support and the integral stalks of an open finite
phase. Both comparisons precede the choice of additive character. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite
namespace DimensionGrowth
open FourierConstructibleCurve EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Field Ω] [IsSepClosed Ω]
local notation "M" => ModuleCat.{0} (Integral k)
local notation "V" => Spec (.of A)
local notation "D" r:arg => fourierIntegralLevelDiagram (k := k) r

/-- At any geometric point the full coefficient diagram is regular. -/
@[no_expose] def bettiRegularPhaseStalk (r : A) (s : Spec (.of Ω) ⟶ V) :
    regularCoefficientDiagram k ≅ (D r) ⋙ (Scheme.pointSmallEtale s).sheafFiber := by
  let Φ := Scheme.pointSmallEtale s
  apply regularTowerIso
  · intro a
    have := (phaseLevel_scalarQuotient (k := k) r a).epi
    exact inferInstanceAs (Epi (Φ.sheafFiber.map ((D r).map (homOfLE a.le_succ).op)))
  · intro a
    obtain ⟨φ,hφ⟩ := Spec.map_surjective s
    let f := φ.hom
    let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
    have base (c : k) : f (algebraMap k A c) = algebraMap k Ω c := rfl
    obtain ⟨z,hz⟩ := exists_root k Ω (f r)
    let et := (finiteEtale_fibre k A r).1
    let L := levelSheaf r et a
    let w := characterStalkEvaluation r et (universal k (ZMod (2^a))) f base ⟨z,hz⟩
    let e := (pointStalkOfEq hφ L).symm ≪≫ w.toModuleIso
    let R := ModuleCat.restrictScalars.{0} (modPow k a)
    exact ⟨((Φ.sheafFiberCompIso R).app L ≪≫ R.mapIso e).symm⟩

/-- Germs on the compactification at a point of the open follow the very
same regular tower after open restriction and extension by zero. -/
@[no_expose] def bettiOpenRegularStalk (r : A) {U X : Scheme.{0}}
    (w : U ⟶ V) [IsOpenImmersion w] (j : U ⟶ X) [IsOpenImmersion j] (s : Spec (.of Ω) ⟶ U) :
    regularCoefficientDiagram k ≅ ((D r) ⋙ etaleModuleOpenRestriction w (Integral k) ⋙
      extensionByZero j (Integral k)) ⋙ (Scheme.pointSmallEtale (s ≫ j)).sheafFiber := by
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := M)
  let E := etaleModuleOpenRestriction w (Integral k)
  let c : E ⋙ Φ ≅ (Scheme.pointSmallEtale (s ≫ w)).sheafFiber :=
    Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction M w).symm Φ ≪≫ arithmeticPullbackStalk w M s
  exact bettiRegularPhaseStalk r (s ≫ w) ≪≫ Functor.isoWhiskerLeft (D r) c.symm ≪≫
    Functor.isoWhiskerLeft ((D r) ⋙ E) (extensionByZero_interiorStalk (R := Integral k) j s).symm

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (S : Set (Vec K n))
    (cx : ∃ b, complexity S b) (finite : S.Finite)
local notation "small" => (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)).trans (by decide : (0 : WithBot ℕ∞) ≤ 1)
local notation "W" => domainOpen S cx small

/-- The points of the finite open scheme are precisely the tuples on the
original geometric fibre, including on a reducible fibre. -/
@[no_expose] def bettiFiniteOpenPoints : S ≃ (W).toScheme := by
  let π := structureMap S cx small
  let C := fourierConstructibleCompactification (vanishingIdeal K S) (W)
  have : LocallyOfFiniteType π := by
    change LocallyOfFiniteType ((W).ι ≫ Spec.algebraMap K _)
    rw [← C.obj.ι_π]
    infer_instance
  have : IsLocallyNoetherian (W).toScheme := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsLocallyArtinian (W).toScheme := .of_topologicalKrullDim_le_zero
    ((W).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le
        (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite))))
  exact (pointEquiv S cx small).trans ((pointEquivClosedPoint π).trans
    (Equiv.subtypeUnivEquiv (fun x ↦ isClosed_singleton (x := x))))

end DimensionGrowth
