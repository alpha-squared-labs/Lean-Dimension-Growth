/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizedPhasePeriod
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizedPhasePeriod
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalPhaseDeckSpace
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedRiemannHurwitz
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentSmoothCompletion
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameGaloisKernel
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveSquareClassNorm
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension

/-! The normalization of the parameter line in the prime-field Artin–Schreier cover,
with its original affine chart, extended deck action and boundary Riemann–Hurwitz formula. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.Curves
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier
open EtaleCompactSections.ParameterProjectiveLine Stacks.AlgebraicGeometry.ProjPolyChart CurveRamification
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {K : Type} [Field K] [IsAlgClosed K] {P : K[X]} [NeZero P]
local notation "c" => parameterCompactification K P
local notation "j₀" => (c).j

private def puncturesEquivRootOption : punctures K (j₀) ≃ Option ↥P.roots.toFinset := by
  classical
  let e : {a : K // a ∈ P.roots} ≃ ↥P.roots.toFinset :=
    Equiv.subtypeEquivRight fun _ ↦ Multiset.mem_toFinset.symm
  exact (Equiv.ofBijective _ (boundaryOfRoot_bijective K P (NeZero.ne P))).symm.trans e.optionCongr

local instance primeParameterFinitePunctures : Finite (punctures K (j₀)) := Finite.of_equiv _ (puncturesEquivRootOption (P := P)).symm

theorem parameterPunctures_card : Nat.card (punctures K (j₀)) = P.roots.toFinset.card + 1 := by
  classical
  rw [Nat.card_congr (puncturesEquivRootOption (P := P)),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]

omit [IsAlgClosed K] in
/-- The generic restriction of the specified principal parameter chart to its rational function field. -/
def parameterChartToRatFunc : Localization.Away P →+* RatFunc K :=
  IsLocalization.Away.lift P (g := algebraMap K[X] (RatFunc K))
    (((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (NeZero.ne P)).isUnit)

omit [IsAlgClosed K] in
theorem parameterChartToRatFunc_onPolynomial (h : K[X]) :
    parameterChartToRatFunc (P := P) (algebraMap K[X] (Localization.Away P) h) = algebraMap K[X] (RatFunc K) h :=
  IsLocalization.Away.lift_eq _ _ h

omit [IsAlgClosed K] in
theorem parameterChartToRatFunc_injective : Function.Injective (parameterChartToRatFunc (P := P)) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers P) _).mpr
  intro h t
  rw [parameterChartToRatFunc_onPolynomial,parameterChartToRatFunc_onPolynomial,
    (IsFractionRing.injective K[X] (RatFunc K)).eq_iff,
    (IsLocalization.injective (Localization.Away P) (powers_le_nonZeroDivisors_of_noZeroDivisors (NeZero.ne P))).eq_iff]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (r : Localization.Away P)
local notation "k₀" => ZMod p
local notation "A" => Localization.Away P
local notation "π" => Spec.algebraMap (A) (Cover (k₀) r)
local notation "v" => (π) ≫ (j₀)
local notation "N" => (v).normalization
local notation "g" => (v).fromNormalization
local notation "i" => (v).toNormalization
local notation "q" => (g) ≫ projToSpecCoeff K 1
local notation "et" => (finiteEtale_fibre (k₀) (A) r).1
local notation "V" => siteObject (k₀) r (et)
local notation "a₀" x:arg => coverDeckSchemeIso (V) (siteDeckIso r (et) x).symm
local instance primeParameterChartDomain : IsDomain (A) := Localization.Away.isDomain (NeZero.ne P)
local instance primeParameterFiniteAffine : IsFinite (π) := by
  have mf := Module.Finite.of_basis (finiteEtale_fibre (k₀) (A) r).2.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap (A) (Cover (k₀) r)))).mpr
    (RingHom.finite_algebraMap.mpr mf)
local instance primeParameterEtaleAffine : Etale (π) := (V).prop
local instance primeParameterChartQuasiSeparated : QuasiSeparated (j₀) :=
  @AlgebraicGeometry.instQuasiSeparatedOfMonoScheme _ _ _ (inferInstanceAs (Mono (c).j))
local instance primeParameterCompositeQuasiSeparated : QuasiSeparated (v) := AlgebraicGeometry.quasiSeparated_comp (π) (j₀)
attribute [local instance] finiteCoverNormalization_open
omit [IsAlgClosed K] in
open scoped WithZero in
/-- Prime-to-characteristic pole test for the integral source of the canonical model,
using the parameter chart's own inclusion in `K(T)`. -/
theorem primeParameterCoverIntegral_of_pole (ν : Valuation (RatFunc K) ℤᵐ⁰) [ν.IsTrivialOn K] {m : ℕ}
    (pole : ν.ord (parameterChartToRatFunc r) = -(m : ℤ)) (pos : 0 < m) (nd : ¬ p ∣ m) :
    IsIntegral (Spec (.of (Cover (k₀) r))) := by
  apply rationalPhaseCoverIntegral_of_pole (k := k₀) r parameterChartToRatFunc parameterChartToRatFunc_injective ν pole pos
  simpa only [ZMod.ringChar_zmod_n] using nd

variable [int : IsIntegral (Spec (.of (Cover (ZMod p) r)))]
local instance primeParameterFiniteProjection : IsFinite (g) := parameterCover_normalization_finite K P («V» := Spec (.of (Cover (k₀) r))) (π)
local instance primeParameterIntegralLine : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance primeParameterProperLine : IsProper (projToSpecCoeff K 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
local instance primeParameterRelativeDimensionLine : SmoothOfRelativeDimension 1 (projToSpecCoeff K 1) := smoothOfRelativeDimension_projToSpecCoeff K 1
local instance primeParameterSmoothLine : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
local instance primeParameterCurveLine : IsCurve K (projToSpecCoeff K 1) := { topologicalKrullDim_eq_one := lineDimension K }

/-- The canonical finite completion in the given integral additive cover. Its projection
to the original projective line and its cartesian étale chart are the normalization maps. -/
def primeParameterDeckModel : CoverCompactification K (projToSpecCoeff K 1) (j₀) (π) := by
  have : IsIntegral (c).Xbar := lineIntegral K
  have : IsAffineHom (v) := IsAffineHom.of_comp (v) (projToSpecCoeff K 1)
  have : IsDominant (v) := (v).isDominant_of_isOpenMap (v).isOpenMap
  have : LocallyQuasiFinite (v) := inferInstanceAs (LocallyQuasiFinite ((π) ≫ (c).j))
  obtain ⟨dim,sm⟩ := geometricCoverCompletion_smooth (v) (projToSpecCoeff K 1) (lineDimension K)
  have : IsIntegral N := inferInstanceAs (IsIntegral (Scheme.Hom.normalization (X := Spec (.of (Cover (k₀) r))) (v)))
  have : Smooth (q) := SmoothOfRelativeDimension.smooth 1 _
  have fin : Finite {x : (c).Xbar // x ∉ Set.range (c).j} := inferInstanceAs (Finite (punctures K (j₀)))
  refine ⟨N,q,i,finiteCoverNormalization_open (π) (j₀),g,(v).toNormalization_fromNormalization,rfl,
    { topologicalKrullDim_eq_one := dim },inferInstance,inferInstance,inferInstance,
    finiteCoverNormalization_isPullback (π) (j₀),
    Set.finite_coe_iff.mp (finiteCoverNormalization_finiteBoundary (π) (j₀)),?_⟩
  intro x off
  apply curve_closedPoint_of_ne_generic dim.le
  intro eq
  apply off
  rw [eq]
  exact ((genericPoint_spec N).mem_open_set_iff (i).isOpenEmbedding.isOpen_range).mpr
    (by simpa using Set.range_nonempty (i).base)

local notation "C" => primeParameterDeckModel (p := p) r

/-- Inverse translation by a parameter in the prime field extends to the complete model. -/
def primeParameterDeck (a : ZMod p) : (C).Vb ≅ (C).Vb := normalizedPhaseDeck r (et) (j₀) a

theorem primeParameterDeck_over (a : ZMod p) : (primeParameterDeck r a).hom ≫ (C).fb = (C).fb :=
  (v).normalizationMap_fromNormalization (v) _ _

theorem primeParameterDeck_chart (a : ZMod p) :
    (C).j ≫ (primeParameterDeck r a).hom = (a₀ a).hom ≫ (C).j :=
  (v).toNormalization_normalizationMap (v) _ _

theorem primeParameterDeck_period (a : ZMod p) :
    (CategoryTheory.End.of (primeParameterDeck r a).hom) ^ p = 1 := by
  have period := normalizedPhaseDeck_pow r (et) (j₀) a
  rw [ZMod.ringChar_zmod_n] at period
  exact period

/-- Distinct translations remain distinct as morphisms of the normalized proper curve. -/
theorem primeParameterDeck_faithful : Function.Injective (fun a : ZMod p ↦ (primeParameterDeck r a).hom) := by
  intro a b eq
  have affine : (a₀ a).hom = (a₀ b).hom := by
    apply (cancel_mono (C).j).mp
    exact (primeParameterDeck_chart r a).symm.trans
      ((congrArg ((C).j ≫ ·) eq).trans (primeParameterDeck_chart r b))
  have specEq : Spec.map (CommRingCat.ofHom (deck (k₀) r (-a)).val) =
      Spec.map (CommRingCat.ofHom (deck (k₀) r (-b)).val) := affine
  have root := ConcreteCategory.congr_hom (Spec.map_injective specEq) (generator (k₀) r)
  change (deck (k₀) r (-a)).val (generator (k₀) r) = (deck (k₀) r (-b)).val (generator (k₀) r) at root
  rw [deck_generator,deck_generator] at root
  let basis := (finiteEtale_fibre (k₀) (A) r).2.some
  let : Nonempty (Fin (Fintype.card (k₀))) := ⟨⟨0,Fintype.card_pos⟩⟩
  let : Nontrivial (Cover (k₀) r) := basis.repr.toEquiv.nontrivial
  exact neg_injective ((algebraMap (k₀) (Cover (k₀) r)).injective (add_left_cancel root))

theorem primeParameterDeck_order {a : ZMod p} (ha : a ≠ 0) :
    orderOf (CategoryTheory.End.of (primeParameterDeck r a).hom) = p := by
  apply orderOf_eq_prime (primeParameterDeck_period r a)
  intro trivial
  apply ha
  apply primeParameterDeck_faithful r
  exact (congrArg CategoryTheory.End.asHom trivial).trans (DimensionGrowth.Fourier.normalizedPhaseDeck_zero r (et) (j₀)).symm

theorem primeParameterDeck_overField (a : ZMod p) : (primeParameterDeck r a).hom ≫ (C).q = (C).q := by
  rw [←(C).hq,←Category.assoc,primeParameterDeck_over]

theorem primeParameterDeck_preserves (a : ZMod p) (x : (C).Vb) :
    (primeParameterDeck r a).hom x ∈ Set.range (C).j ↔ x ∈ Set.range (C).j := by
  classical
  have bd (z : (C).Vb) := finiteCoverNormalization_boundary (π) (j₀) z
  have pt := congrArg (fun f : (C).Vb ⟶ binaryProjectiveLine K ↦ f x) (primeParameterDeck_over r a)
  change (C).fb ((primeParameterDeck r a).hom x) = (C).fb x at pt
  apply not_iff_not.mp
  exact (bd _).trans ((not_congr (congrArg (· ∈ Set.range (j₀)) pt).to_iff).trans (bd _).symm)

local instance primeParameterIntegralModel : IsIntegral (C).Vb := (C).isCurve.toIsVariety.toIsIntegral
local instance primeParameterDominantProjection : IsDominant (C).fb :=
  CoverCompactification.dominant_of_etale_cover (j₀) (π) (C)

private theorem primeParameterDegree_rank :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (C).fb (CoverCompactification.coverDegree (j₀) (π) (C)) := by
  have : IsNormal (binaryProjectiveLine K) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (projToSpecCoeff K 1))
  exact isFiniteLocallyFreeOfRank_degreeOver_of_not_constant (C).q (projToSpecCoeff K 1) (C).fb (C).hq
    (not_constant_of_isDominant (C).q (projToSpecCoeff K 1) (C).fb (C).hq)

theorem primeParameterDeckModel_degree : CoverCompactification.coverDegree (j₀) (π) (C) = p := by
  let d := CoverCompactification.coverDegree (j₀) (π) (C)
  have rank := primeParameterDegree_rank (p := p) r
  have onOpen : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (π) d :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback (C).isPullback
  let x := (π) (genericPoint (Spec (.of (Cover (k₀) r))))
  let b := (finiteEtale_fibre (k₀) (A) r).2.some
  have : Module.Finite (A) (Cover (k₀) r) := Module.Finite.of_basis b
  have : Module.Free (A) (Cover (k₀) r) := Module.Free.of_basis b
  calc
    d = (π).finrank x := ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq (π) d).mp onOpen x).symm
    _ = Module.rankAtStalk (R := A) (Cover (k₀) r) x := Scheme.Hom.finrank_SpecMap_algebraMap (A) (Cover (k₀) r) x
    _ = p := by
      rw [Module.rankAtStalk_eq_finrank_of_free]
      exact ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)).trans (ZMod.card _)

/-- Every fibre of the finite projection has scheme-theoretic rank `p`, including the
fibres over the zeros of `P` and infinity. -/
theorem primeParameterDeckModel_rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (C).fb p := by
  have rank := primeParameterDegree_rank (p := p) r
  rwa [primeParameterDeckModel_degree] at rank

/-- The quotient of the compactified function field by the geometric translations is
the function field of the original projective line. All its automorphisms are exhibited. -/
theorem primeParameterDeckModel_functionFieldDeck :
    letI := (C).fb.functionFieldMap.hom.toAlgebra
    IsGalois (binaryProjectiveLine K).functionField (C).Vb.functionField ∧
      ∃ e : ZMod p ≃ ((C).Vb.functionField ≃ₐ[(binaryProjectiveLine K).functionField] (C).Vb.functionField),
        ∀ a, (e a).toRingEquiv.toRingHom = (primeParameterDeck r a).hom.functionFieldMap.hom := by
  have rank := primeParameterDeckModel_rank (p := p) r
  have : Flat (C).fb :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation (C).fb).mp
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (C).fb p)).2.1
  let y := genericPoint (binaryProjectiveLine K)
  apply finiteFlat_deckGalois (C).fb (k₀) (fun a ↦ (primeParameterDeck r a).hom)
    (primeParameterDeck_over r) (primeParameterDeck_faithful r) y
  exact ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq (C).fb p).mp rank y).trans (Nat.card_zmod p).symm

/-- Riemann–Hurwitz for the actual degree-`p` normalization, with the distinct zeros of
the denominator and infinity as the downstairs punctures. -/
theorem primeParameterDeckModel_puncturedRH :
    2 - 2 * (genus (C).q : ℤ) - (Nat.card {z : (C).Vb // z ∉ Set.range (C).j} : ℤ) =
      (p : ℤ) * (2 - ((P.roots.toFinset.card + 1 : ℕ) : ℤ)) -
       ∑ x ∈ (C).finite_compl.toFinset, ((differentMultiplicity (C).fb x : ℤ) + 1 - index (C).fb x) := by
  simpa only [primeParameterDeckModel_degree,parameterPunctures_card] using
    CoverCompactification.puncturedRiemannHurwitz (j₀) (π) (C)

end DimensionGrowth.Fourier
