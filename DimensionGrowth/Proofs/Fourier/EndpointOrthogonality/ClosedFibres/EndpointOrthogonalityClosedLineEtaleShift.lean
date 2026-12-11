/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineDerivedShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage

/-! The closed-family constant-line shift persists on the actual standard
proper model after étale changes of the geometric parameter algebra. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K Λ S : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field Λ] [Finite Λ] [CharP Λ 2]
  [CommRing S] [Algebra K S] (N : ModuleCat.{0} Λ) [Module.Finite Λ N]
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K S (T)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K S)))
local notation "aBar" => pullback.fst (T).p (g)
local notation "M" => ModuleCat.{0} Λ
local notation "L" V:arg => (constantSheaf (Scheme.smallEtaleTopology V) M).obj N
local notation "X" A:arg => Spec (.of (Polynomial A))
local notation "Y" A:arg => Spec (.of A)
local notation "H" model:arg d:arg => chartCompactHigherImage model Λ d

/-- Étale pullback of compact direct images of a constant coefficient module,
in the Cartesian square of the actual projective compactifications. -/
def closedLineConstant_etaleHigherComparison [Etale (g)] (d : ℕ) :
    (arithmeticPullback (g) M).obj (((H (T) d)).obj (L (X K))) ≅
      ((H (W) d)).obj (L (X S)) := by
  let ext := (extensionByZeroArithmeticIso (standardLineOpenCartesian K S (T)) Λ).app (L (X K)) ≪≫
    (extensionByZero (W).j Λ).mapIso (arithmeticPullbackConstant M (a) N)
  exact (etaleParameterHigherIso (IsPullback.of_hasPullback (T).p (g)).flip Λ d).app _ ≪≫
    ((EtaleBaseChange.push (W).p Λ).rightDerived d).mapIso ext

/-- Closed-line compact integration vanishes off degree two after every étale
change of parameter. -/
theorem closedLineConstant_etaleHigher_off [Etale (g)] (d : ℕ) (off : d ≠ 2) :
    IsZero (((H (W) d)).obj (L (X S))) :=
  ((arithmeticPullback (g) M).map_isZero (closedLineConstant_higher_off K Λ N d off)).of_iso
    (closedLineConstant_etaleHigherComparison K Λ S N d).symm

/-- The whole relative top compact image is the constant module on the
étale parameter algebra. -/
def closedLineConstant_etaleHigher_top [Etale (g)] :
    ((H (W) 2)).obj (L (X S)) ≅ (L (Y S)) :=
  (closedLineConstant_etaleHigherComparison K Λ S N 2).symm ≪≫
    (arithmeticPullback (g) M).mapIso (closedLineConstant_higher_top K Λ N) ≪≫
    arithmeticPullbackConstant M (g) N

/-- The corresponding bounded-below object is concentrated in degree two
with the original coefficient module, on the whole étale parameter scheme. -/
def closedLineConstant_etaleCompactShift [Etale (g)] :
    (chartCompactImage (W) Λ).obj (L (X S)) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (Y S).smallEtaleTopology M) 2).obj (L (Y S)) :=
  boundedRightDerived_single (EtaleBaseChange.push (W).p Λ) _ 2
    (closedLineConstant_etaleHigher_top K Λ S N) (closedLineConstant_etaleHigher_off K Λ S N)

end DimensionGrowth.EndpointOrthogonality
