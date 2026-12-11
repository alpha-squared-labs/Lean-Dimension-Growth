/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCharacterSummand
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedUnitLocus
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleCutTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedRestriction
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenGeometricRank
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional

/-! On a closed geometric fibre the additive and quadratically twisted
character towers agree with their uncut versions, including the original
successor maps, compact cohomology and specialized inverse limits. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
open BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def pullbackIdentity (X : Scheme.{0}) (Λ : Type) [CommRing Λ] :
    arithmeticPullback (𝟙 X) (ModuleCat.{0} Λ) ≅ 𝟭 (ModSheaf X Λ) := by
  let site : openSite (𝟙 X) ≅ 𝟭 X.Etale :=
    MorphismProperty.Over.mapId (P := @Etale) (Q := ⊤) (X := X) (f := 𝟙 X) (hf := rfl)
  exact arithmeticPullbackOpenRestriction (ModuleCat.{0} Λ) (𝟙 X) ≪≫
    Functor.sheafPushforwardContinuousId' site _ _

private def fullInteriorComparison {X : Scheme.{0}} {Λ : Type} [CommRing Λ]
    (O : X.Opens) (all : (O : Set X) = Set.univ) {F G : ModSheaf X Λ}
    (e : (arithmeticPullback O.ι (ModuleCat.{0} Λ)).obj F ≅
      (arithmeticPullback O.ι (ModuleCat.{0} Λ)).obj G) : F ≅ G := by
  exact ((pullbackIdentity X Λ).app F).symm ≪≫ fourierRestriction_insideOpen (𝟙 X) O
    (all ▸ Set.subset_univ _) e ≪≫ (pullbackIdentity X Λ).app G

variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) S) = S)
local notation "A" => fourierComponentRing S
local notation "X" => Spec (.of (A))
local notation "Λ" => Integral k

/-- On a closed support the chosen additive cut preserves each sheaf up to isomorphism. -/
@[no_expose] def closedCutLevel (F : ModSheaf (X) (Λ)) : M.cut.obj F ≅ F :=
  fullInteriorComparison M.interiorOpen
    (by change interior M.locus = Set.univ; rw [M.locus_eq_univ_of_closed closed, interior_univ])
    (M.cut_interior F).some

/-- The same objectwise conclusion holds on the actual localized quadratic unit chart. -/
@[no_expose] def closedUnitCutLevel (F : ModSheaf (Spec (.of M.unitChart)) (Λ)) : M.unitChartCut.obj F ≅ F :=
  fullInteriorComparison M.unitChartInterior
    (by change interior M.unitChartLocus = Set.univ; rw [M.unitChartLocus_eq_univ_of_closed closed, interior_univ])
    (M.unitChartCut_interior F).some

variable [Fintype k]

/-- With the original reduction maps, the cut additive character tower
on a closed support is isomorphic to the uncut tower on its affine closure. -/
@[no_expose] def closedAdditiveCharacterTower [Nontrivial (fourierComponentRing S)]
    [Algebra k (fourierComponentRing S)] :
    fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut ≅ fourierIntegralLevelDiagram (k := k) M.phase :=
  EndpointOrthogonality.regularResidualSheafTowerIso M.phase _ (M.cut_regularReduction_epi)
    (fun a ↦ ⟨closedCutLevel M closed ((fourierIntegralLevelDiagram (k := k) M.phase).obj (op a))⟩)

/-- The closed-fibre character module with no constructible cut. -/
def closedAdditiveModule (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  letI := phaseCoordinateRing_nontrivial M
  letI := geometricTwo_neZero odd
  letI := ((algebraMap (Alg k) (A)).comp (algebraMap k (Alg k))).toAlgebra
  let j := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base.j
  let H := fourierCompactModuleFunctor j (Λ) i
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (fourierIntegralLevelDiagram (k := k) M.phase ⋙ H))

include closed in
set_option maxHeartbeats 600000 in
@[no_expose] def closedAdditiveCompactIso (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    M.compactModule odd ι ψ i ≅ closedAdditiveModule M odd ι ψ i := by
  letI := phaseCoordinateRing_nontrivial M
  letI := geometricTwo_neZero odd
  letI := ((algebraMap (Alg k) (A)).comp (algebraMap k (Alg k))).toAlgebra
  let j := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base.j
  let H := fourierCompactModuleFunctor j (Λ) i
  change (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
    (limit (fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut ⋙ H)) ≅ _
  exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso
    (HasLimit.isoOfNatIso (Functor.isoWhiskerRight (closedAdditiveCharacterTower M closed) H))

/-- With trivial quadratic unit the shared rank is computed on the uncut
affine character diagram. Proper base change identifies the original open
compactification in dimensions zero and one with the same compact module. -/
theorem geometricRank_eq_closedAdditiveModule {m : ℕ} (base : EtaleData) (P : Phase k m n)
    (t : Vec (Alg k) m) (model : ConstructiblePhaseModel (k := k) (P.domain t) (P.value t))
    (support : zeroLocus (Alg k) (vanishingIdeal (Alg k) (P.domain t)) = P.domain t)
    (unit : ∀ x ∈ P.domain t, P.unit t x = 1)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    (base.withGeometricRanks ι).rank P ψ t i = Module.finrank Coeff (closedAdditiveModule model odd ι ψ i) := by
  apply Eq.trans _ (closedAdditiveCompactIso model support odd ι ψ i).toLinearEquiv.finrank_eq
  by_cases small : affineDim (P.domain t) ≤ 1
  · have opened : IsOpen model.locus := model.locus_eq_univ_of_closed support ▸ isOpen_univ
    let C := fourierConstructibleCompactification (vanishingIdeal (Alg k) (P.domain t)) model.interiorOpen
    obtain ⟨low,high⟩ := model.geometricOpenModels_agree opened
      Stacks.EtaleCohomology.properBaseChangeOverAlgClosed C odd ι ψ i
    rw [geometricRanks_low base ι P ψ t i small,
      geometricOpenRanks_eq base ι P ψ t i unit (model.toOpenPhaseModel opened)]
    exact (low.some ≪≫ high.some.symm).toLinearEquiv.finrank_eq
  · exact geometricRanks_constructible base ι P ψ t i odd (lt_of_not_ge small) unit model

variable {u : Vec (Alg k) n → Alg k} (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "B" => U.unitChart
local notation "Y" => Spec (.of (B))
local notation "loc" => algebraMap (A) (B)
local notation "alg" => ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
local notation "D" => signedTower (k := k) (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz)

/-- The complete signed dyadic diagram, with its actual transition maps,
is uncut on the unit chart of a closed fibre. -/
@[no_expose] def closedSignedCharacterTower :
    letI := U.unitChart_nontrivial nz
    letI := (alg)
    (D) ⋙ U.unitChartCut ≅ (D) := by
  letI := U.unitChart_nontrivial nz
  letI := (alg)
  have : Algebra.FiniteType (Alg k) (B) := Algebra.FiniteType.trans (S := (A)) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap (Alg k) (B)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNoetherian (Y) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap (Alg k) (B)) }
  let pb := arithmeticPullback (𝟙 (Y)) (ModuleCat.{0} (Λ))
  let unitor (T : ℕᵒᵖ ⥤ ModSheaf (Y) (Λ)) : T ⋙ pb ≅ T :=
    Functor.isoWhiskerLeft T (pullbackIdentity (Y) (Λ)) ≪≫ Functor.rightUnitor T
  have two := (geometricTwo_neZero odd).out
  let cmp := signedCut_restrictionTower (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz)
    (Alg k) two.isUnit (IsLocalization.Away.algebraMap_isUnit U.phase) (𝟙 (Y)) U.unitChartCut
    (fun F ↦ ⟨pb.mapIso (closedUnitCutLevel U closed F)⟩)
  exact (unitor _).symm ≪≫ cmp ≪≫ unitor _

def closedSignedModule (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  letI := U.unitChart_nontrivial nz
  letI := (alg)
  let H := fourierCompactModuleFunctor (U.unitCompactification odd).j (Λ) i
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((D) ⋙ H))

include closed in
@[no_expose] def closedSignedCompactIso (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    M.signCompactModule U nz odd ι ψ i ≅ closedSignedModule M U nz odd ι ψ i := by
  letI := U.unitChart_nontrivial nz
  letI := (alg)
  let H := fourierCompactModuleFunctor (U.unitCompactification odd).j (Λ) i
  let cmp := closedSignedCharacterTower M closed U nz odd
  exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso
    (HasLimit.isoOfNatIso (Functor.isoWhiskerRight cmp H))

/-- The common rank for a nowhere-vanishing, nontrivial quadratic unit
on a closed fibre is the dimension of the uncut signed module. -/
theorem geometricRank_eq_closedSignedModule {m : ℕ} (base : EtaleData) (P : Phase k m n)
    (t : Vec (Alg k) m) (value : ConstructiblePhaseModel (k := k) (P.domain t) (P.value t))
    (unit : ConstructiblePhaseModel (k := k) (P.domain t) (P.unit t))
    (support : zeroLocus (Alg k) (vanishingIdeal (Alg k) (P.domain t)) = P.domain t)
    (nonzero : ∀ x ∈ P.domain t, P.unit t x ≠ 0) (nontrivial : ¬ ∀ x ∈ P.domain t, P.unit t x = 1)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    (base.withGeometricRanks ι).rank P ψ t i = Module.finrank Coeff (closedSignedModule value unit nonzero odd ι ψ i) :=
  (geometricRanks_kummer base ι P ψ t i value unit nonzero odd nontrivial).trans
    (closedSignedCompactIso value support unit nonzero odd ι ψ i).toLinearEquiv.finrank_eq

end DimensionGrowth.Deligne
