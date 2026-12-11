/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleLineProjection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterModuleLine
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedIncidenceRegularModule
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateEmbedding

/-! The residual line on the whole parameter scheme. The calculation works
over each finite binary algebra and with no choice of an Artin–Schreier root. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom EtaleBaseChange
attribute [local instance] Sheaf.monoidalCategory HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] [odd : NeZero (2 : K)]
    {S : Scheme.{0}} (g : S ⟶ Spec (.of K)) [lt : LocallyOfFiniteType g]
    (a : ℕ) {Λ : Type} [CommRing Λ] [algΛ : Algebra (ZMod (2^a)) Λ] [finΛ : Finite Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "N" => ModuleCat.of Λ Λ
local notation "T" => standardLineProjectiveCompactification K
local notation "P" => pullback (T).p g
local notation "q" => pullback.snd (T).p g
local notation "F" => arithmeticPullback (q) M
local notation "H" d:arg => (push (q) Λ).rightDerived d
local notation "U" Z:arg => Sheaf.tensorUnitIsoConstantSheaf (Scheme.smallEtaleTopology Z) M

/-- Throughout a locally finite type parameter, the second direct image
of a pulled-back finite binary coefficient line on the relative projective
line is the given module sheaf, including its monodromy. -/
@[no_expose] def projectiveParameterLineHigher (G : ModSheaf S Λ) (hG : IsEtaleModuleLine G) :
    (H 2).obj ((F).obj G) ≅ G :=
  etaleLineHigherOfConstant (q) G hG 2 ((H 2).mapIso (U (P)) ≪≫
    (projectiveParameterBinaryModuleIso K g a Λ).symm ≪≫ (U S).symm)

omit [IsAlgClosed K] lt in
include algΛ finΛ odd in
private theorem constantProjectiveOff (d : ℕ) (hd : d+1 ≠ 2) :
    IsZero ((H (d+1)).obj (𝟙_ (ModSheaf (P) Λ))) := by
  let C := (constantSheaf (P).smallEtaleTopology M).obj N
  let A := (forget₂ M AddCommGrpCat.{0}).obj N
  have ann (x : A) : (2^a) • x = 0 := by rw [← Nat.cast_smul_eq_nsmul (ZMod (2^a)), ZMod.natCast_self, zero_smul]
  let e := moduleHigherUnderlyingIso (q) C (d+1) ≪≫
    ((abelianEtalePush (q)).rightDerived (d+1)).mapIso (constantUnderlyingAbelian (X := (P)) N)
  have z := (binaryHigher_off (q) (d+1) (projectiveLine_binaryOffBound K g d hd) A a ann).of_iso e
  have hc : IsZero ((H (d+1)).obj C) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (sheafCompose S.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})).map_injective
    exact z.eq_of_src _ _
  exact hc.of_iso ((H (d+1)).mapIso (U (P)))

omit [IsAlgClosed K] lt in
include algΛ finΛ odd in
/-- Outside degree two, every strictly positive higher direct image of
the pulled-back line vanishes on the same base. -/
theorem projectiveParameterLineOff (G : ModSheaf S Λ) (hG : IsEtaleModuleLine G)
    (d : ℕ) (hd : d+1 ≠ 2) : IsZero ((H (d+1)).obj ((F).obj G)) := by
  let Y := etaleLineTensorEquivalence G hG
  let := Y.toAdjunction.isLeftAdjoint
  let : Y.functor.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  let e := (H (d+1)).mapIso (ρ_ ((F).obj G)).symm ≪≫
    ((etaleLineHigherProjection (q) G hG (d+1)).app (𝟙_ _)).symm
  exact (Y.functor.map_isZero (constantProjectiveOff K g a d hd)).of_iso e

variable (A : Type) [CommRing A] [Algebra K A] [LocallyOfFiniteType (Spec.algebraMap K A)]
local notation "B" => Spec (.of A)
local notation "W" => standardLineBaseCompactification K A (T)
local notation "π" => standardCompactLineProjection A
local notation "b" => Spec.algebraMap K A

/-- The actual derived compact image on the affine parameter line is a
single copy of the original locally free coefficient line in degree two. -/
@[no_expose] def affineParameterLineCompactShift (G : ModSheaf (B) Λ) (hG : IsEtaleModuleLine G) :
    (chartCompactImage (W) Λ).obj ((arithmeticPullback (π) M).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (ModSheaf (B) Λ) 2).obj G := by
  apply boundedRightDerived_single (push (W).p Λ) _ 2
    (standardLineRelative_compactEqProjective_pos K A G 1 ≪≫ projectiveParameterLineHigher K (b) a G hG)
  intro j hj
  cases j with
  | zero =>
    exact affineLine_relativeCompactDegreeZero A (W) _ (arithmeticPullback_locallyConstant M (π) G hG)
  | succ d =>
    exact (projectiveParameterLineOff K (b) a G hG d hj).of_iso (standardLineRelative_compactEqProjective_pos K A G d)

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "g" => Spec.algebraMap (Alg k) (R)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "G" χ:arg => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 χ
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- On the original incidence chart the complete closed contribution of
one free coordinate is its residual character in degree two, even when
the residual torsor is nonsplit. -/
@[no_expose] def closedIncidenceOriginal_binaryModuleShift (a : ℕ) {Λ : Type} [CommRing Λ]
    [Algebra (ZMod (2^a)) Λ] [Finite Λ] (ψ : AddChar k Λ) :
    (chartCompactImage (V) Λ).obj (E.freeChartCharacter h l (Z) Λ ψ) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology (ModuleCat.{0} Λ)) 2).obj (G ψ) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  have ann (x : Λ) : (2^a) • x = 0 := by rw [← Nat.cast_smul_eq_nsmul (ZMod (2^a)), ZMod.natCast_self, zero_smul]
  exact E.closedIncidenceOriginal_singleConcentration h l D ψ a ann ≪≫
    (DerivedCategory.Plus.singleFunctor _ 2).mapIso (E.closedIncidenceOriginal_projectiveHigher h l D ψ 1 ≪≫
      projectiveParameterLineHigher (Alg k) (g) a (G ψ) (characterSheaf_isLocallyLine _ _ ψ))

open ArtinSchreierTwist.FiniteCoefficients
local notation "L" a:arg => Level k a
local notation "χ" a:arg => universal k (ZMod (2^a))

/-- The nonsplit comparison at every precision of the actual regular
group-ring coefficients of the original phase. -/
@[no_expose] def closedIncidenceOriginal_regularModuleShift (a : ℕ) :
    (chartCompactImage (V) (L a)).obj (E.freeChartCharacter h l (Z) (L a) (χ a)) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology (ModuleCat.{0} (L a))) 2).obj (G (χ a)) := by
  have := finite_level k a
  exact E.closedIncidenceOriginal_binaryModuleShift h l D a (χ a)

end DimensionGrowth.Endpoint
