/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineHigherDegrees
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveCharacterCohomology

/-! Compact cohomology of the actual finite-character sheaf on the
geometric standard line. The split permutation sheaf computes the
groups before extending coefficients in cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field k] [Fintype k] [Algebra k K]
variable {S : Type} [Field S] [Finite S] [CharP S 2]
local notation "D" => (1 : K[X])
local notation "A" => Localization.Away D
local notation "t" => algebraMap K[X] A X
local instance : IsDomain A := Localization.Away.isDomain one_ne_zero
local notation "et" => (finiteEtale_fibre k A t).1
local notation "Z" => siteObject k t et
local notation "F" ψ:arg => characterSheaf t et ψ
local notation "c" => parameterCompactification K D
local notation "J" => generatorCompactOpen K k D
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "L" U:arg T:arg => (constantSheaf (U).smallEtaleTopology (ModuleCat T)).obj (ModuleCat.of T T)
local instance : IsFinite (Z).hom := (generatorCover_properties K k D one_ne_zero).2.1
local instance : IsDomain (Cover k t) := by
  let : IsDomain (Localization.Away ((D).comp (X ^ Fintype.card k - X : K[X]))) :=
    Localization.Away.isDomain (generatorPolynomial_comp_ne_zero K k D one_ne_zero)
  let e := (parameterCover_localization k D).choose
  exact Function.Injective.isDomain e.toRingHom e.injective

omit [Finite S] in
private theorem oddSheets (odd : ringChar k ≠ 2) : (Fintype.card k : S) = 1 := by
  let : Algebra (ZMod 2) S := ZMod.algebra _ _
  have h : (Fintype.card k : ZMod 2) = 1 :=
    (ZMod.natCast_mod (Fintype.card k) 2).symm.trans (by rw [FiniteField.odd_card_of_char_ne_two odd]; rfl)
  simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 2) S) h

/-- The original permutation summand computes the cohomology of the
generator line with constant coefficients, including degree zero. -/
def affinePermutation_generator (S : Type) [Field S] (d : ℕ) :
    compactCohomology (c).j (coverPermutationSheaf S Z) d ≃+
    compactCohomology (J) (L ((Z).left) S) d := by
  let split := finiteEtaleBasisSheets et (finiteEtale_fibre k A t).2.some
  let cmp := permutationGeometricDirectImageIso Z S split.choose_spec.choose_spec.choose
    split.choose_spec.choose_spec.choose_spec.choose split.choose_spec.choose_spec.choose_spec.choose_spec
  let H := sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ d
  exact (H.mapIso ((extensionByZero (c).j S).mapIso cmp)).addCommGroupIsoToAddEquiv.trans
    (generatorCompactShapiro K k D one_ne_zero (L ((Z).left) S) d)

variable (ψ : AddChar k S) (odd : ringChar k ≠ 2)
include odd in
private theorem affineFiniteCharacter_of_regular (d : ℕ) (van : Subsingleton (affineCharacterGroup K k d)) :
    Subsingleton (compactCohomology (c).j (F ψ) d) := by
  let : Algebra (ZMod 2) S := ZMod.algebra _ _
  let e := affineCharacter_generator K k d
  let coords := compactBinaryFieldCoordinates (J) S d
  let eqv := (affinePermutation_generator K k S d).trans coords
  let r := binaryFieldCharacterRetract t ψ (oddSheets k odd)
  apply subsingleton_of_forall_eq 0
  intro x
  have z : compactEvaluation (c).j r.i d x = 0 := by
    apply eqv.injective
    exact funext fun a ↦ e.symm.injective (van.elim _ _)
  calc x = compactEvaluation (c).j r.r d (compactEvaluation (c).j r.i d x) := by
         rw [← compactEvaluation_comp_apply,r.retract,compactEvaluation_id_apply]
       _ = 0 := by rw [z,map_zero]

include odd in
/-- In degree two the nontrivial character summand is killed by the odd
sheet trace on the compactification of the parameter line itself. -/
theorem affineFiniteCharacter_second (nt : ψ ≠ 1) : Subsingleton (compactCohomology (c).j (F ψ) 2) := by
  let : IsIntegral P := lineIntegral K
  let : IsProper (lineBase K) := lineProper K
  let : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
  have : IsEmpty {b : K // b ∈ (D).roots} := ⟨fun b ↦ by simpa using b.property⟩
  have : Finite {x // x ∉ Set.range (J)} := Finite.of_equiv _ (generatorCompactOpen_boundaryEquiv K k D one_ne_zero)
  have : Finite {x : P // x ∉ Set.range (c).j} := Finite.of_surjective _ (boundaryOfRoot_bijective K D one_ne_zero).surjective
  let src := (affinePermutation_generator K k S 2).trans
    (geometricCurve_compactBinaryFieldDegree (lineBase K) (lineDimension K) (J) S)
  let base := geometricCurve_compactBinaryFieldDegree (lineBase K) (lineDimension K) (c).j S
  obtain ⟨T,_,sur,sheet,enum⟩ := finiteEtaleBasisSheets et (finiteEtale_fibre k A t).2.some
  have card : (Fintype.card k : S) = 1 := oddSheets k odd
  have detection := compactTopDetected_of_fieldRetract (c).j _ (oddScalarRetract Z sur sheet enum (by simpa using card)) src base
  have det := compactTopDetected_retract (c).j (binaryFieldCharacterRetract t ψ card) detection
  apply subsingleton_of_forall_eq 0
  intro x
  apply det x
  intro a
  rw [topTwistIntegralCover_toConstant_zero t et ψ nt _ a]
  simpa only [zero_smul,Limits.zero_comp,map_zero] using
    (compactEvaluation_scalar (c).j (0 : F ψ ⟶ (L (Spec (.of A)) S)) (0:S) 2 x).symm

include odd in
/-- Degrees zero, one and two of the actual nontrivial character sheaf vanish.
Finite Galois descent on the function field supplies every larger degree. -/
theorem affineFiniteCharacter_vanish (nt : ψ ≠ 1) (d : ℕ) :
    Subsingleton (compactCohomology (c).j (F ψ) d) := by
  rcases d with _ | _ | _ | n
  · exact affineFiniteCharacter_of_regular K k ψ odd 0 (affineCharacter_degreeZero K k)
  · exact affineFiniteCharacter_of_regular K k ψ odd 1 (affineCharacter_degreeOne K k)
  · exact affineFiniteCharacter_second K k ψ odd nt
  · exact affineFiniteCharacter_of_regular K k ψ odd (n+3) (affineCharacter_higher K k n)

end DimensionGrowth.EndpointOrthogonality
