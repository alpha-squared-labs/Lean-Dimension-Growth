/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacter
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPunctureCoordinates
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPolynomialConductor
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCurveBrauer

/-! The coordinate Artin–Schreier character on the complement of an
arbitrary finite set of geometric points of the projective line containing
infinity. The compact Euler characteristic uses the absolute Swan
conductors of the same coordinate character at the specified places. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Polynomial
open scoped Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierInfinity KloostermanPolynomialCover
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (K : Type) [Field K] [IsAlgClosed K] (T : Finset (Point K 2))
    (pole : kloostermanInfinity K ∈ T)
local notation "A₀" => Localization.Away (1 : K[X])
local notation "W₀" => Spec (.of (A₀))
local notation "v₀" => (parameterCompactification K (1 : K[X])).j
local notation "U₀" => (coordinatePuncturedLine K T).toScheme
local notation "j₀" => (coordinatePuncturedLine K T).ι
local instance : IsProper (lineBase K) := lineProper K
local instance : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance : IsDomain (A₀) := Localization.Away.isDomain one_ne_zero

private theorem coordinateInfinity_image :
    (Marmon.projectiveClosedPointEquiv (kloostermanInfinity K)).val = parameterInfinity K := by
  apply (notMem_parameterLineChart_iff K _).mp
  intro h
  apply (parameterChart_mem_iff K _).mp h
  rw [kloostermanInfinity,Marmon.projectiveClosedPointEquiv_mk]
  apply (Marmon.mem_vectorPrime_iff _ (MvPolynomial.isHomogeneous_X K (1 : Fin 2))).mpr
  simp

omit [IsAlgClosed K] in
private theorem affineChart_one (y : binaryProjectiveLine K) : y ∈ Set.range (v₀) ↔ y ≠ parameterInfinity K := by
  constructor
  · rintro ⟨x,rfl⟩ h
    apply (notMem_parameterLineChart_iff K _).mpr rfl
    exact ⟨parameterInclusion (1 : K[X]) x,h⟩
  · intro h
    obtain ⟨x,rfl⟩ : y ∈ Set.range (parameterLineChart K) := by
      by_contra miss
      exact h ((notMem_parameterLineChart_iff K _).mp miss)
    exact (parameterLineChart_mem K _ _).mpr ((Ideal.ne_top_iff_one _).mp x.isPrime.ne_top)

/-- The canonical map from the prescribed punctured line into the full affine coordinate chart. -/
def puncturedCharacterInclusion : (U₀) ⟶ (W₀) :=
  IsOpenImmersion.lift (v₀) (j₀) (by
    rintro _ ⟨x,rfl⟩
    apply (affineChart_one K _).mpr
    exact fun eq ↦ (mem_coordinatePuncturedLine K T _).mp x.property ⟨_,pole⟩
      ((coordinateInfinity_image K).trans eq.symm))

private theorem inclusion_fac : puncturedCharacterInclusion K T pole ≫ (v₀) = (j₀) :=
  IsOpenImmersion.lift_fac ..

instance : IsOpenImmersion (puncturedCharacterInclusion K T pole) := by
  unfold puncturedCharacterInclusion
  infer_instance

local notation "inc" => puncturedCharacterInclusion K T pole

private instance cofinite_affine : Finite {x : (W₀) // x ∉ Set.range (inc)} := by
  let : Finite (punctures K (j₀)) := Finite.of_equiv T (coordinatePunctureEquiv K T)
  let h (x : {y : (W₀) // y ∉ Set.range (inc)}) : punctures K (j₀) :=
    ⟨(v₀) x.val, fun ⟨t,ht⟩ ↦ x.property ⟨t,(v₀).isOpenEmbedding.injective
      ((congrArg (fun f : (U₀) ⟶ binaryProjectiveLine K ↦ f t) (inclusion_fac K T pole)).trans ht)⟩⟩
  exact Finite.of_injective h (fun x y eq ↦ Subtype.ext ((v₀).isOpenEmbedding.injective (congrArg (fun t : punctures K (j₀) ↦ t.val) eq)))

variable (k : Type) [Field k] [Fintype k] [Algebra k K] {S : Type} [Field S] [Finite S] [CharP S 2]
local notation "t₀" => algebraMap K[X] (A₀) X
local notation "L₀" ψ:arg => characterSheaf (t₀) (finiteEtale_fibre k (A₀) (t₀)).1 ψ
local notation "pullL" ψ:arg => (arithmeticPullback (inc) (ModuleCat.{0} S)).obj (L₀ ψ)

private theorem rank_congr {U X : Scheme.{0}} {S : Type} [Field S] {i j : U ⟶ X}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : i = j) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (d : ℕ) :
    finrank S ((fourierCompactModuleFunctor i S d).obj F) = finrank S ((fourierCompactModuleFunctor j S d).obj F) := by
  subst j
  rfl

/-- The compact ranks on the geometric open defined by these exact homogeneous coordinates. -/
def puncturedCharacterRank (ψ : AddChar k S) (d : ℕ) : ℕ :=
  finrank S ((fourierCompactModuleFunctor (j₀) S d).obj (pullL ψ))

variable [NeZero (2 : K)]

/-- Over the geometric affine line only the first compact group can survive on deleting finitely many points. -/
theorem puncturedCharacterRank_vanish (ψ : AddChar k S) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    puncturedCharacterRank K T pole k ψ 0 = 0 ∧ ∀ d, puncturedCharacterRank K T pole k ψ (d+2) = 0 := by
  have outer : ∃ y ∈ closure (Set.range (j₀)), y ∉ Set.range (j₀) := by
    refine ⟨parameterInfinity K,(j₀).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace _ _,?_⟩
    rw [Scheme.Opens.range_ι]
    exact fun inside ↦ (mem_coordinatePuncturedLine K T _).mp inside ⟨_,pole⟩ (coordinateInfinity_image K)
  constructor
  · have : Subsingleton ((fourierCompactModuleFunctor (j₀) S 0).obj (pullL ψ)) :=
      compactDegreeZero (j₀) outer _ (arithmeticPullback_locallyConstant _ (inc) _ (characterSheaf_isLocallyLine _ _ ψ))
    exact finrank_zero_of_subsingleton
  · intro d
    have vanish := EndpointOrthogonality.affineFiniteCharacter_vanish K k ψ odd nt (d+2)
    have eq := compactCohomology_cofiniteInterior (inc) (v₀) (lineBase K) (L₀ ψ) d
    have : Subsingleton ((fourierCompactModuleFunctor ((inc) ≫ (v₀)) S (d+2)).obj (pullL ψ)) :=
      eq.toEquiv.subsingleton_congr.mp vanish
    exact (rank_congr (inclusion_fac K T pole) (pullL ψ) (d+2)).symm.trans finrank_zero_of_subsingleton

/-- Each puncture except infinity adds one to the first compact rank. -/
theorem puncturedCharacterRank_first (ψ : AddChar k S) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    puncturedCharacterRank K T pole k ψ 1 = T.card - 1 := by
  let pt (x : T) := curveClosedPoint (lineBase K) (Marmon.projectiveClosedPointEquiv x.val)
  have val (x : T) : pt x default = (Marmon.projectiveClosedPointEquiv x.val).val := pointOfClosedPoint_apply ..
  have dist : Function.Injective fun x : T ↦ pt x default :=
    fun x y h ↦ Subtype.ext (Marmon.projectiveClosedPointEquiv.injective (Subtype.ext (by simpa only [val] using h)))
  have bd (y : binaryProjectiveLine K) : y ∉ Set.range ((inc) ≫ (v₀)) ↔ ∃ x : T, pt x default = y := by
    rw [inclusion_fac,Scheme.Opens.range_ι]
    change y ∉ coordinatePuncturedLine K T ↔ _
    simp only [mem_coordinatePuncturedLine,not_forall,not_not,val]
  have eq := puncturedAffineCharacter_firstRank K k (inc) pt dist bd ψ odd nt
  let top : T := ⟨_,pole⟩
  have chart (x : T) : pt x default ∈ Set.range (v₀) ↔ x ≠ top := by
    rw [affineChart_one,val,← coordinateInfinity_image K]
    exact not_congr ⟨fun h ↦ Subtype.ext (Marmon.projectiveClosedPointEquiv.injective (Subtype.ext h)),fun h ↦ by subst x; rfl⟩
  apply (rank_congr (inclusion_fac K T pole) (pullL ψ) 1).symm.trans
  apply eq.trans
  simp_rw [chart]
  rw [show (Finset.univ.filter (fun x : T ↦ x ≠ top)) = Finset.univ.erase top by ext; simp,Finset.card_erase_of_mem (Finset.mem_univ top),Finset.card_univ,Fintype.card_coe]

/-- The finite-coefficient Grothendieck–Ogg–Shafarevich formula on this exact
punctured line, at arbitrary prolongations, for the nontrivial coordinate character. -/
theorem puncturedCharacter_absoluteEuler (ψ : AddChar k S) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (O : T → ValuationSubring (GenericPoint K)) (above : ∀ x : T,
      (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) = (FixedSquareEllipticOpen.parameterPlace x.val).valuationSubring) :
    (puncturedCharacterRank K T pole k ψ 0 : ℝ) - puncturedCharacterRank K T pole k ψ 1 +
        puncturedCharacterRank K T pole k ψ 2 =
      (2 - (T.card : ℝ)) - (∑ x : T, coefficientSwan (O x) (characterLine (character ψ root))).toReal := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  have swan (a : RatFunc K) (ha : a = value (X : K[X]))
      (r : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) a) :
      (∑ x : T, coefficientSwan (O x) (characterLine (character ψ r))) = 1 := by
    subst a
    simpa only [natDegree_X,Nat.cast_one] using
      polynomialCharacterSwan_sum (p := p) ψ nt (X : K[X]) (by simp) (by simp) r T pole O above
  obtain ⟨zero,high⟩ := puncturedCharacterRank_vanish K T pole k ψ odd nt
  have count : 1 ≤ T.card := Finset.card_pos.mpr ⟨_,pole⟩
  rw [zero,high 0,puncturedCharacterRank_first K T pole k ψ odd nt,swan _ rfl root,Nat.cast_sub count]
  simp
  ring

end DimensionGrowth.Fourier
