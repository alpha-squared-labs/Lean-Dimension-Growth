/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalRetract
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetArithmeticComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSimultaneousValueTensor
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerCoordinates

/-! The unprojected two-factor tower is the sheaf of functions on the
actual simultaneous cover with regular integral coefficients, including
the reduction in every consecutive pair of levels. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom BettiPhaseGraph
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "Λ₀" => Integral k
local notation "X" => Spec (.of A)
local notation "J" => (X).smallEtaleTopology
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "T" => EndpointOrthogonality.regularCoefficientDiagram k
local notation "P" => universalPermutationTower (k := k) r
local notation "vals" => permutationValueSheaf (Λ := Λ₀) (V)
local notation "red" n:arg => reduce k (Nat.le_succ n)
local notation "q" n:arg => modPow k n
local notation "level" n:arg => Level k n

def universalPermutationValuesIso : (T) ⋙ (vals) ≅ (P) := by
  let e (n : ℕ) := permutationValueResidueIso (V) (q n)
  let f : (T) ⋙ (vals) ⟶ (P) := NatTrans.ofOpSequence (fun n ↦ (e n).hom) (by
    intro n
    simp only [universalPermutationTower,fourierIntegralCoefficientDiagram,Functor.ofOpSequence_map_homOfLE_succ,Functor.comp_map]
    apply Sheaf.hom_ext
    apply sheafify_hom_ext (J) _ _ (((P).obj ⟨n⟩).property)
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let u := EndpointOrthogonality.regularReduction k n.le_succ
    let v := (permutationValuePresheaf (V)).map u
    have left := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality (J) v) W) x
    have right := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift (J)
      (changeFreeSections (red n) (V) ≫ Functor.whiskerRight
        (toSheafify (J) ((freeSections (level n) (X)).obj (V))) (ModuleCat.restrictScalars (red n)))
      (((restrictCoeff (X) (red n)).obj (permutationSheaf r (et) (level n))).property)) W) x
    exact (congrArg ((e n).hom.hom.app W) left.symm).trans
      ((permutationValueResidueIso_unit (V) (q n) W _).trans (right.symm.trans
        (congrArg ((changeDeckPermutationSheaf (red n) r (et)).hom.app W)
          (permutationValueResidueIso_unit (V) (q (n+1)) W x).symm))))
  have (n : ℕᵒᵖ) : IsIso (f.app n) := (e n.unop).isIso_hom
  let := NatIso.isIso_of_isIso_app f
  exact asIso f

variable (s : A) (unit : IsUnit s) (two : IsUnit (2:A))
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "quad" => KummerSign.permutationSheaf s (et₂) (Λ₀)
local notation "lift" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ₀))
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "fn" => ModuleCat.uliftFunctor.{1,0} (Λ₀) ⋙ locallyConstantCoefficient (Λ₀) (Y) ⋙ etaleModuleDirectImage.{0,0} (Λ₀) (π)

/-- This is an isomorphism of coefficient towers on the finite-field base,
so every natural compact Frobenius commutes with it. -/
def universalSheetFunctionsIso :
    ((P) ⋙ tensorCoefficientRight (quad)) ⋙ (lift) ≅ (T) ⋙ (fn) :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (universalPermutationValuesIso r).symm _) (lift) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((T) ⋙ (vals)) (coefficientTensorSheafIso (quad))) (lift) ≪≫
    Functor.isoWhiskerLeft (T) (Functor.isoWhiskerRight (simultaneousValueTensorIso (k := k) r s unit two (Λ₀)).symm (lift)) ≪≫
    Functor.isoWhiskerLeft (T) (arithmeticCoverSheetIso r s unit two (Λ₀))

end DimensionGrowth.Deligne
