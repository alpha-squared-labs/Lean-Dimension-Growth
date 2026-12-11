/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonRationalFrobenius
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerWeights
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryPerfection
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFiniteTate
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantFrobeniusZero
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonCupDuality
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveSection
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonFamilyConstructibility
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopDimension
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticSchemeTrace

/-! The Frobenius spaces for the point estimate are the complexified
rational cohomology of the geometric constant tower on the input
projective scheme. Its perfect levels give finiteness, and its first
binary level suffices to bound all positive cohomological degrees. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Module
open Stacks.EtaleCohomology Stacks.InverseSystem Stacks.Frobenius StacksDraft.Perfect
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {n r b : ℕ} {k : Type} [Field k] [Fintype k]
    (ds : Fin r → Fin (b+1)) (fs : Fin r → Poly k n) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "π" => projectiveProjection k fs (fun i ↦ (ds i).val) hom
local notation "Z" => (Arrow.mk (π)).left
local notation "site" => BigEtaleSite.ofSet ({Z} : Set Scheme.{0})
local notation "X" => (site).obj (Z) (BigEtaleSite.contains_ofSet _ (Set.mem_singleton (Z)))
local notation "d" => n-r-1
local notation "j" => CompactificationOf.ofProper (π)
local notation "line" => LAdicSheaf.constantSystem (site) (X) 2
local notation "C_" a => compactSupportFrobeniusCohomology (ZMod (2^(a+1))) (π) (j) (Alg k)
  (LAdicSheaf.levelComplex (site) (X) 2 (line) a)
local notation "V" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology
  (site) (X) 2 (π) (j) (Alg k) (line) i

local instance : IsNoetherian (Z) := by
  have : IsLocallyNoetherian (Z) := LocallyOfFiniteType.isLocallyNoetherian (π)
  have : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace (π)
  exact {}

/-- Perfection of all finite compact complexes of the original constant tower. -/
abbrev projectiveConstantLevelsPerfect : Prop :=
  ∀ a : ℕ, IsPerfect (DerivedCategory.Plus.ι.obj (C_ a))

/-- The finite list of ordinary direct images of the universal binary
line used by a smooth projective fibre of dimension `n-r-1`. -/
def ProjectiveFamilyConstructible : Prop :=
  ∀ i ≤ 2*(d), IsBigSiteConstructibleEtaleModule (familySite n r b)
    ((familySite n r b).obj _ familySite_contains_base) (ZMod 2)
      (((etaleModuleDirectImage.{0,0} (ZMod 2) (universalProjection (n := n) ds)).rightDerived i).obj
        (universalConstant ds))

/-- Proper base change for the universal projective family over its
integer coefficient space, in every degree and after every base change. -/
theorem universalProjection_baseChange (n : ℕ) (ds : Fin r → Fin (b+1)) :
    CohomologyCommutesWithBaseChange.{0,0} (universalProjection (n := n) ds) :=
  proper_torsionBaseChange _

omit [Fintype k] in
/-- The same constructibility and proper base change which bound the
middle rank imply perfection at every precision on the arithmetic fibre. -/
theorem projectiveConstantLevelsPerfect_of_family [NeZero (2 : Alg k)]
    [SmoothOfRelativeDimension (d) (π)] [GeometricallyIntegral (π)]
    (hc : ProjectiveFamilyConstructible (n := n) ds)
    (bc : CohomologyCommutesWithBaseChange.{0,0} (universalProjection (n := n) ds)) :
    projectiveConstantLevelsPerfect ds fs hom := by
  let Y := fieldBaseChange (Over.mk (π)) (Alg k)
  let g : Y ⟶ Spec (.of (Alg k)) := pullback.snd (π) (specAlgebraMap k (Alg k))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian g }
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  exact properConstantLevelsPerfect_of_binary (K := Alg k) (site) (X) (π) (d)
    (fourierSmoothIntegral_dimension g (d)).le (fun i hi ↦ finite_projectiveBinaryCohomology ds fs hom bc i (hc i hi))

omit [Fintype k] in
/-- Over a geometric fibre of odd characteristic (or characteristic zero),
the compact complexes of the smooth integral projective fibre are perfect
at every binary precision. -/
theorem projectiveConstantLevelsPerfect_proved [NeZero (2 : Alg k)]
    [SmoothOfRelativeDimension (d) (π)] [GeometricallyIntegral (π)] :
    projectiveConstantLevelsPerfect ds fs hom :=
  projectiveConstantLevelsPerfect_of_family ds fs hom
    (fun i _ ↦ universalDirectImage_constructible ds i) (universalProjection_baseChange n ds)

variable (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    (perfect : projectiveConstantLevelsPerfect ds fs hom)
local notation "T" => LAdicSheaf.geometricPerfectTower (site) (X) 2 (π) (j) (Alg k) p q card (line)
  (constantTowerLevel_powExact (site) (X)) perfect
local notation "geomFr" i => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
  (site) (X) 2 (π) (j) (Alg k) p q card (line) i

include p q card perfect in
/-- Finite dimensionality in all degrees of the original rational
geometric cohomology, using the finite integral inverse limit. -/
theorem projectiveRationalCohomology_finite (i : ℤ) : Module.Finite ℚ_[2] (V i) := by
  have := finite_limitCohomology (T) i
  let e := geometricTowerRationalIso (site) (X) (π) (j) (Alg k) p q card (line)
    (constantTowerLevel_powExact (site) (X)) perfect i
  exact Module.Finite.equiv e.toLinearEquiv.symm

include p q card perfect in
/-- The rational compact cohomology of the geometric constant line
on a geometrically integral projective fibre has rank one in degree zero. -/
theorem projectiveRationalDegreeZero [GeometricallyIntegral (π)] :
    finrank ℚ_[2] (V 0) = 1 := by
  let e := geometricTowerRationalIso (site) (X) (π) (j) (Alg k) p q card (line)
    (constantTowerLevel_powExact (site) (X)) perfect 0
  exact e.toLinearEquiv.finrank_eq.trans (perfectTower_rationalRank_of_cyclicLevels (T) 0
    (fun a ↦ ⟨(projectiveConstantTowerDegreeZero ds fs hom a).toAddEquiv⟩))

/-- Frobenius acts as the identity on the original zeroth rational group of the
geometrically integral projective fibre. -/
theorem projectiveRationalFrobeniusZero [GeometricallyIntegral (π)] : (geomFr 0) = 𝟙 _ := by
  let Y := fieldBaseChange (Over.mk (π)) (Alg k)
  let g : Y ⟶ Spec (.of (Alg k)) := pullback.snd (π) (specAlgebraMap k (Alg k))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  exact properRationalFrobeniusZero (site) (X) (π) (Alg k) 2 p q card

include p q card perfect in
/-- The degree-zero case of the binary upper bound. -/
theorem projectiveRationalDegreeZero_le_one [GeometricallyIntegral (π)] :
    finrank ℚ_[2] (V 0) ≤ 1 :=
  (projectiveRationalDegreeZero ds fs hom p q card perfect).le

include p q card perfect in
/-- Smoothness of the given relative dimension and geometric
integrality give the range of the actual rational Frobenius spaces. -/
theorem projectiveRationalCohomology_range [NeZero (2 : Alg k)]
    [SmoothOfRelativeDimension (d) (π)] [GeometricallyIntegral (π)]
    (i : ℤ) (hi : Nontrivial (V i)) : 0 ≤ i ∧ i ≤ 2*((d : ℕ) : ℤ) := by
  have lo : 0 ≤ i := by
    by_contra! neg
    exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero
      (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg
        (site) (X) 2 (π) (j) (Alg k) (line) i neg))
  refine ⟨lo,?_⟩
  lift i to ℕ using lo
  by_contra! high
  let Y := fieldBaseChange (Over.mk (π)) (Alg k)
  let g : Y ⟶ Spec (.of (Alg k)) := pullback.snd (π) (specAlgebraMap k (Alg k))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian g }
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  have dim := fourierSmoothIntegral_dimension g (d)
  have bound := fourierGeometricQcqsVanishing (d) g dim.le 1
  have zero := bound _ (by simpa only [pow_one] using finiteModelConstant_annihilator Y) i (by omega)
  let e := properConstantTowerCohomology (K := Alg k) (site) (X) (π) 0 i
  let B₀ := (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 2)) (i : ℤ)).obj
    (DerivedCategory.Plus.ι.obj (C_ 0))
  have : Subsingleton B₀ := e.injective.subsingleton
  have rank := geometricCompactRank_le_binary (site) (X) (π) (j) (Alg k) p q card (line)
    (constantTowerLevel_powExact (site) (X)) perfect i
  have := projectiveRationalCohomology_finite ds fs hom p q card perfect i
  have pos := Module.finrank_pos (R := ℚ_[2]) (M := V (i : ℤ))
  exact (not_lt_of_ge (rank.trans_eq (Module.finrank_zero_of_subsingleton (M := B₀)))) pos

variable (ι : ℚ_[2] →+* ℂ)
local notation "coeffH" i => complexCoordinates ι (V ((i : ℕ) : ℤ))
local notation "Fr" i => complexFrobenius ι (geomFr ((i : ℕ) : ℤ))

/-- The trace identity of Stacks 03V2 for the arithmetic projection of
the input equations, with the constant tower on both sides. -/
def projectiveConstantTrace : Prop :=
  (∑ᶠ (v : closedPoints (Z)) (_ : residueDegree (π) v.val = 1),
    LinearMap.trace ℚ_[2] _ (LAdicSheaf.rationalStalkFrobenius (site) (X) 2 (line) v.val
      (finite_residueField (π) v.val v.property))) = ∑ᶠ i : ℤ,
    (if Even i then (1 : ℚ_[2]) else -1) * LinearMap.trace ℚ_[2] (V i) (geomFr i).hom

/-- Stacks 03V2 applied to the actual projective fibre counts the
degree-one closed points by its rational geometric Frobenius. -/
theorem projectiveConstantTrace_proved (h2 : 2 ≠ p) : projectiveConstantTrace ds fs hom p q card :=
  arithmeticSchemeTrace (site) (X) 2 (π) (j) (Alg k) p q card h2 (line)

/-- At precision `2^(a+1)` the alternating trace of the perfect
complex counts the rational points in the same residue ring. -/
def projectiveLevelTraces : Prop :=
  ∀ a, traceAtLevel (T) a = (Nat.card (EtaleSections (π)) : ZMod (2^(a+1)))

/-- The rational trace formula is equivalent to the finite trace
identities for the original flat tower on the arithmetic fibre. -/
theorem projectiveConstantTrace_iff_levels :
    projectiveConstantTrace ds fs hom p q card ↔ projectiveLevelTraces ds fs hom p q card perfect := by
  let N := Nat.card (EtaleSections (π))
  have alt := LAdicSheaf.alternating_trace_rationalGeometricCompactlySupportedFrobenius_of_flat
    (site) (X) 2 (π) (j) (Alg k) p q card (line) (constantTowerLevel_powExact (site) (X)) perfect
  unfold projectiveConstantTrace
  rw [constantTower_pointSum (site) (X) (π)]
  change (N : ℚ_[2]) = _ ↔ _
  rw [show (∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[2]) else -1) *
    LinearMap.trace ℚ_[2] (V i) (geomFr i).hom) = (padicTrace (T) : ℚ_[2]) from alt]
  constructor
  · intro h a
    have pad : (N : ℤ_[2]) = padicTrace (T) := by exact_mod_cast h
    rw [← toZModPow_padicTrace, ← pad, map_natCast]
  · intro levels
    have pad : (N : ℤ_[2]) = padicTrace (T) := by
      apply eq_of_toZModPow_succ_eq
      intro a
      rw [map_natCast, toZModPow_padicTrace]
      exact (levels a).symm
    exact_mod_cast pad

/-- At each precision the trace of the geometric perfect complex agrees
with the number of sections of the arithmetic fibre in the residue ring. -/
theorem projectiveLevelTraces_proved (h2 : 2 ≠ p) : projectiveLevelTraces ds fs hom p q card perfect :=
  (projectiveConstantTrace_iff_levels ds fs hom p q card perfect).1
    (projectiveConstantTrace_proved ds fs hom p q card h2)

/-- The prescribed arithmetic Frobenius and its own integral middle
group supply the smooth-fibre input. Only Tate restriction, duality,
the middle weight, point trace and the geometric comparison inputs
occur as hypotheses. -/
theorem smoothFibre_of_arithmeticTrace [NeZero (2 : Alg k)] [SmoothOfRelativeDimension (d) (π)]
    [GeometricallyIntegral (π)]
    (bc : CohomologyCommutesWithBaseChange.{0,0} (universalProjection (n := n) ds))
    (trace : projectiveConstantTrace ds fs hom p q card) :
    letI : ∀ i : ℤ, Module.Finite ℚ_[2] (V i) := projectiveRationalCohomology_finite ds fs hom p q card perfect
    (∀ i < (d), TateDegree (Fintype.card k) i (Fr i)) →
    ∀ dual : ∀ i < (d), (coeffH (2*(d)-i)) ≃ₗ[ℂ] Dual ℂ (coeffH i),
      (∀ i (hi : i < (d)) x y, dual i hi ((Fr (2*(d)-i)) x) ((Fr i) y) =
        (Fintype.card k : ℂ)^(d) * dual i hi x y) →
      (∀ z ∈ (Fr (d)).charpoly.roots, ‖z‖ ≤ (Fintype.card k : ℝ)^(((d : ℕ) : ℝ)/2)) →
      ∃ A : SmoothFrobenius (Fintype.card k) (d) (Nat.card (EtaleSections (π))),
        Nonempty (IntegralMiddle.{1} ds fs A) := by
  let := projectiveRationalCohomology_finite ds fs hom p q card perfect
  unfold projectiveConstantTrace at trace
  rw [constantTower_pointSum (site) (X) (π)] at trace
  intro low dual pairing weight
  let A : SmoothFrobenius (Fintype.card k) (d) (Nat.card (EtaleSections (π))) :=
    { H := fun i ↦ coeffH i, F := fun i ↦ Fr i,
      traceFormula := arithmeticTrace_to_complex ι (fun i ↦ V i) (fun i ↦ geomFr i) (d) _
        (projectiveRationalCohomology_range ds fs hom p q card perfect) trace,
      lower := low, duality := dual, pairing := pairing, middleWeight := weight }
  exact ⟨A,integralMiddle_of_constantTower ds fs hom p q card perfect bc ι
    (complexCoordinatesEquiv ι (V ((d : ℕ) : ℤ)))⟩

local notation "Hq" i => V ((i : ℕ) : ℤ)
local notation "Fq" i => (geomFr ((i : ℕ) : ℤ)).hom

local notation "lowerTate" => ∀ (i : ℕ), 0 < i → i < (d) → if i % 2 = 0 then
  finrank ℚ_[2] (Hq i) = 1 ∧ (Fq i) = (Fintype.card k : ℚ_[2])^(i/2) • 1 else Subsingleton (Hq i)
local notation "middleWeight" => ∀ z ∈ ((Fq (d)).charpoly.map ι).roots,
  ‖z‖ ≤ (Fintype.card k : ℝ)^(((d : ℕ) : ℝ)/2)

local notation "Y" => fieldBaseChange (Over.mk (π)) (Alg k)
local notation "g" => geometricFrobeniusBaseChange (Over.mk (π)) (Alg k) p q card
local notation "U_" a => Stacks.Cohomology.GlobalSections.constantModuleSheaf
  (ZMod (2^((a : ℕ)+1))) (Y).smallEtaleTopology

/-- The finite-coefficient low-degree data on the actual geometric fibre.
Odd degrees only require vanishing modulo two. -/
def projectiveFiniteTate : Prop :=
  ∀ i : ℕ, 0 < i → i < (d) → if i % 2 = 0 then
    (∀ a : ℕ, Nonempty (Ext (U_ a) (U_ a) i ≃+ ZMod (2^(a+1)))) ∧
    (∀ (a : ℕ) (z : Ext (U_ a) (U_ a) i),
      constantExtRestriction (ZMod (2^(a+1))) (g) i z = ((Fintype.card k)^(i/2)) • z)
  else Subsingleton (Ext (U_ 0) (U_ 0) i)

include perfect in
/-- The finite-degree restriction and Frobenius tests imply the low-degree
Tate statement for the rational constant tower in the counting reduction. -/
theorem projectiveLowerTate_of_finite
    (levels : projectiveFiniteTate ds fs hom p q card) : lowerTate := by
  intro i pos low
  have h := levels i pos low
  by_cases even : i % 2 = 0
  · rw [ite_eq_left even] at h ⊢
    refine ⟨properConstantRationalRank_of_cyclicExt (site) (X) (π) (Alg k) p q card perfect i h.1,?_⟩
    have scalar := properConstantRationalScalar (site) (X) (π) (Alg k) p q card i
      ((Fintype.card k)^(i/2)) h.2
    rw [scalar, ModuleCat.hom_nsmul, ModuleCat.hom_id, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rfl
  · rw [ite_eq_right even] at h ⊢
    exact properConstantRationalVanish_of_binaryExt (site) (X) (π) (Alg k) p q card perfect i h

/-- The middle-degree weight inequality on the rational cohomology of
the original constant tower, with its own geometric Frobenius. -/
def projectiveMiddleWeight : Prop :=
  letI : ∀ i : ℤ, Module.Finite ℚ_[2] (V i) := projectiveRationalCohomology_finite ds fs hom p q card perfect
  middleWeight

/-- The three geometric conclusions for the rational groups of a
smooth complete intersection in Deligne, Weil I, §7. The weight bound
uses the roots of the rational characteristic polynomial at the given
embedding. -/
def projectiveRationalLaws : Prop :=
  letI : ∀ i : ℤ, Module.Finite ℚ_[2] (V i) := projectiveRationalCohomology_finite ds fs hom p q card perfect
  (lowerTate) ∧
  (∃ dual : ∀ i < (d), (Hq (2*(d)-i)) ≃ₗ[ℚ_[2]] Dual ℚ_[2] (Hq i),
    ∀ i (hi : i < (d)) x y, dual i hi ((Fq (2*(d)-i)) x) ((Fq i) y) =
      (Fintype.card k : ℚ_[2])^(d) * dual i hi x y) ∧ (middleWeight)

/-- Geometric input on the same fibre, using one finite-coefficient
Poincaré trace in top degree at each precision. -/
def projectiveCupLaws : Prop :=
  letI : ∀ i : ℤ, Module.Finite ℚ_[2] (V i) := projectiveRationalCohomology_finite ds fs hom p q card perfect
  (lowerTate) ∧ ConstantCupDuality (fieldBaseChange (Over.mk (π)) (Alg k))
    (geometricFrobeniusBaseChange (Over.mk (π)) (Alg k) p q card)
    (2*(d)) ((Fintype.card k)^(d)) ∧ (middleWeight)

/-- The finite Yoneda traces on the geometric fibre give the full
rational duality law with multiplier the cardinality of the field to
the power of the relative dimension. -/
theorem projectiveRationalLaws_of_cupLaws (laws : projectiveCupLaws ds fs hom p q card perfect ι) :
    projectiveRationalLaws ds fs hom p q card perfect ι := by
  obtain ⟨low, cup, weight⟩ := laws
  have duality (i : ℕ) (hi : i < (d)) :=
    rationalDuality_of_constantLevels (site) (X) (π) (Alg k) p q card perfect
      (2*(d)-i) i ((Fintype.card k)^(d))
      (constantLevelPairings_of_cupDuality (site) (X) (π) (Alg k) p q card
        (2*(d)) (2*(d)-i) i ((Fintype.card k)^(d)) (by omega) cup)
  choose dual pair using duality
  exact ⟨low, ⟨dual, by simpa only [Nat.cast_pow] using pair⟩, weight⟩

/-- Tate restriction, rational Poincaré duality and the middle weight
on the actual Frobenius supply the complex and integral inputs together. -/
theorem smoothFibre_of_rationalLaws [NeZero (2 : Alg k)] [SmoothOfRelativeDimension (d) (π)]
    [GeometricallyIntegral (π)]
    (bc : CohomologyCommutesWithBaseChange.{0,0} (universalProjection (n := n) ds))
    (trace : projectiveConstantTrace ds fs hom p q card)
    (laws : projectiveRationalLaws ds fs hom p q card perfect ι) :
    ∃ A : SmoothFrobenius (Fintype.card k) (d) (Nat.card (EtaleSections (π))),
      Nonempty (IntegralMiddle.{1} ds fs A) := by
  let := projectiveRationalCohomology_finite ds fs hom p q card perfect
  obtain ⟨low,⟨dual,pair⟩,weight⟩ := laws
  choose e he using fun i hi ↦ complexFrobenius_pairing ι (geomFr ((2*(d)-i : ℕ) : ℤ))
    (geomFr (i : ℤ)) (dual i hi) ((Fintype.card k : ℚ_[2])^(d)) (pair i hi)
  have tate (i : ℕ) (hi : i < (d)) : TateDegree (Fintype.card k) i (Fr i) := by
    apply tateDegree_of_rational ι (Fintype.card k) i (geomFr (i : ℤ))
    cases i with
    | zero =>
      refine ⟨projectiveRationalDegreeZero ds fs hom p q card perfect, ?_⟩
      have hdegZeroAction (idx : ℤ) (hidx : idx = 0) : (geomFr idx).hom = 1 := by
        subst idx
        simpa only [ModuleCat.hom_id, Module.End.one_eq_id] using
          congrArg ModuleCat.Hom.hom (projectiveRationalFrobeniusZero ds fs hom p q card)
      simpa only [Nat.zero_div, pow_zero, one_smul] using hdegZeroAction ((0 : ℕ) : ℤ) rfl
    | succ i => exact low _ (Nat.zero_lt_succ i) hi
  apply smoothFibre_of_arithmeticTrace ds fs hom p q card perfect ι bc trace tate e
  · simpa only [map_pow,map_natCast] using he
  · simpa only [complexFrobenius_charpoly] using weight

/-- Frobenius input on the smooth fibres which occur
after the direct low-dimensional, linear and quadratic estimates. -/
def ArithmeticFamilyInput (ι : ℚ_[2] →+* ℂ) : Prop :=
  ∀ (n r b : ℕ), r < n → 2 < n-r → ∀ ds : Fin r → Fin (b+1),
    (∀ i, 2 ≤ (ds i).val) → 0 < r → ¬(r = 1 ∧ ∀ i, (ds i).val = 2) →
    ∀ (k : Type) [Field k] [Fintype k] (prime : Fintype.card k = ringChar k), max 2 b < ringChar k →
      ∀ (fs : Fin r → Poly k n) (degrees : ∀ i, 1 ≤ (ds i).val ∧ (fs i).IsHomogeneous (ds i)),
      ¬(r = 1 ∧ ∀ i, AffinelySeparated (fs i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
      let hom := fun i ↦ (degrees i).2
      let pi := projectiveProjection k fs (fun i ↦ (ds i).val) hom
      SmoothOfRelativeDimension (n-r-1) pi → GeometricallyIntegral pi →
      letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
      let card : Fintype.card k = (ringChar k)^1 := prime.trans (pow_one _).symm
      Nonempty (EtaleSections pi) →
      ∀ P : projectiveConstantLevelsPerfect ds fs hom, projectiveCupLaws ds fs hom (ringChar k) 1 card P ι

/-- The full prime-field affine statement follows from the geometric input on one universal binary
sheaf and the rational Frobenius of its specified smooth fibres.

Proposition 3.2 is stated over arbitrary finite fields. The argument here proves the prime-field
case using an arithmetic fibre comparison. The family input supplies geometric 2-adic duality
and weights on the smooth proper fibres.

O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
theorem affineCompleteIntersection_of_arithmetic (ι : ℚ_[2] →+* ℂ) (input : ArithmeticFamilyInput ι) :
    Claim.affineCompleteIntersection := by
  apply affineCompleteIntersection_of_family.{1}
  intro n r b room largeDim ds deg pos quad
  have fibres := input n r b room largeDim ds deg pos quad
  have bc := universalProjection_baseChange n ds
  refine ⟨universalDirectImage_constructible ds (n-r-1),?_⟩
  intro k _ _ prime large fs degrees sep dim smooth rel integral sectionPoint
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 b).trans_lt large)
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  let P := projectiveConstantLevelsPerfect_proved ds fs (fun i ↦ (degrees i).2)
  have laws := fibres k prime large fs degrees sep dim smooth rel integral sectionPoint P
  exact smoothFibre_of_rationalLaws ds fs (fun i ↦ (degrees i).2) (ringChar k) 1
    (prime.trans (pow_one _).symm) P ι bc
    (projectiveConstantTrace_proved ds fs _ _ _ _ odd.symm)
    (projectiveRationalLaws_of_cupLaws ds fs _ _ _ _ P ι laws)

end DimensionGrowth.Marmon
