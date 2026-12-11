/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierRegularCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactRestrictionCohomologyAction
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ParameterProjectiveLineCompactDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDegreeZero
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The full unit-coefficient affine line in the geometric `Claim.nonsplitOrthogonality` fibre.
These groups use small étale extension by zero on the projective line. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K k : Type) [Field K] [IsAlgClosed K] [Field k] [Fintype k] [Algebra k K] [NeZero (2:K)]
local notation "D" => (1 : K[X])
local notation "A" => Localization.Away D
local notation "t" => algebraMap K[X] A X
local notation "R" => ZMod 2
local notation "Λ" => FiniteCoefficients.Ring k R
local instance : IsDomain A := Localization.Away.isDomain one_ne_zero
local notation "et" => (finiteEtale_fibre k A t).1
local notation "Z" => siteObject k t et
local notation "F" => characterSheaf t et (universal k R)
local notation "c" => parameterCompactification K D
local notation "j" => generatorCompactOpen K k D
local notation "T" => (constantModTwoModule (Z).left)

/-- Cohomology of the universal binary-coefficient additive character on
the whole parameter line, retaining the module over the group ring. -/
abbrev affineCharacterGroup (i : ℕ) :=
  moduleCohomology ((extensionByZero (c).j Λ).obj F) i

/-- Compact Shapiro identifies the underlying group, in every degree,
with the cohomology of the actual generator line with constant coefficients. -/
def affineCharacter_generator (i : ℕ) :
    affineCharacterGroup K k i ≃+ compactCohomology (j) (T) i := by
  let P := coverPermutationSheaf R Z
  let h := sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab) ⋙ Sheaf.functorH.{0} _ i
  have : IsFinite (Z).hom := (generatorCover_properties K k D one_ne_zero).2.1
  let split := finiteEtaleBasisSheets et (finiteEtale_fibre k A t).2.some
  let m : P ≅ (etaleModuleDirectImage (Z).hom R).obj T :=
    permutationGeometricDirectImageIso Z R split.choose_spec.choose_spec.choose
      split.choose_spec.choose_spec.choose_spec.choose split.choose_spec.choose_spec.choose_spec.choose_spec
  exact (compactRestrictionCohomologyEquiv (c).j (algebraMap R Λ) (regularCharacterSheafIso t et R) i).trans
    (((h.mapIso ((extensionByZero (c).j R).mapIso m)).addCommGroupIsoToAddEquiv).trans
      (generatorCompactShapiro K k D one_ne_zero T i))

/-- The generator compactification has its point at infinity on the boundary,
so extension by zero has no nonzero global sections. -/
theorem affineCharacter_degreeZero : Subsingleton (affineCharacterGroup K k 0) := by
  let : IsIntegral (Spec (.of (Cover k t))) := (generatorCover_properties K k D one_ne_zero).1
  let := lineIntegral K
  let idx := generatorCompactOpen_boundaryEquiv K k D one_ne_zero
  have dense := (j).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace
  have boundary : ∃x∈closure (Set.range (j)),x∉Set.range (j) :=
    ⟨(idx none).val,dense (idx none).val,(idx none).property⟩
  have van : Subsingleton (compactCohomology (j) T 0) := compactDegreeZero (j) boundary T
    (P:=fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
  exact (affineCharacter_generator K k 0).injective.subsingleton

/-- There are no finite punctures on the generator line, hence the
actual character group in degree one vanishes. -/
theorem affineCharacter_degreeOne : Subsingleton (affineCharacterGroup K k 1) := by
  let e := (affineCharacter_generator K k 1).trans (generatorCompactFirst_coordinates K k D one_ne_zero)
  let : IsEmpty {b : K // b∈(D).roots} := ⟨fun b ↦ by simpa using b.property⟩
  exact e.injective.subsingleton

/-- In degree two the full universal group has two elements. -/
def affineCharacter_degreeTwo : affineCharacterGroup K k 2 ≃+ ZMod 2 := by
  let : IsEmpty {b : K // b∈(D).roots} := ⟨fun b ↦ by simpa using b.property⟩
  let idx := generatorCompactOpen_boundaryEquiv K k D one_ne_zero
  let : Finite {x // x∉Set.range (j)} := Finite.of_equiv _ idx
  exact (affineCharacter_generator K k 2).trans (compactDegree K (j))

/-- Every deck scalar acts trivially on the actual compact degree two.
An automorphism of its underlying two-element group fixes both elements. -/
theorem affineCharacter_degreeTwo_action (a : k) (x : affineCharacterGroup K k 2) :
    universal k R a • x=x := by
  let χ := universal k R
  let e := affineCharacter_degreeTwo K k
  by_cases zero : x=0
  · simp [zero]
  have moved : χ a • x ≠ 0 := by
    intro hz
    have h := congrArg (fun y : affineCharacterGroup K k 2 ↦ χ (-a) • y) hz
    rw [←mul_smul,←χ.map_add_eq_mul,neg_add_cancel,χ.map_zero_eq_one,one_smul,smul_zero] at h
    exact zero h
  have unique : ∀ b d : ZMod 2,b≠0 → d≠0 → b=d := by decide
  exact e.injective (unique _ _ (fun h ↦ moved (e.injective (h.trans e.map_zero.symm))) (fun h ↦ zero (e.injective (h.trans e.map_zero.symm))))

open scoped TensorProduct in
/-- Specializing the cohomology module at any nontrivial binary
character kills its whole degree-two group. -/
theorem affineCharacter_degreeTwo_specialization (S : Type) [Field S] [Algebra Λ S]
    (nontriv : ∃ a : k,algebraMap Λ S (universal k R a)≠1) :
    Subsingleton (S ⊗[Λ] affineCharacterGroup K k 2) := by
  obtain ⟨a,ne⟩ := nontriv
  let g := universal k R a
  have killed (s : S) (x : affineCharacterGroup K k 2) :
      s ⊗ₜ[Λ] x=0 := by
    have same (v : S) : (algebraMap Λ S g * v) ⊗ₜ[Λ] x = v ⊗ₜ[Λ] x := by
      rw [←Algebra.smul_def,TensorProduct.smul_tmul,affineCharacter_degreeTwo_action]
    let d := (algebraMap Λ S g-1)⁻¹*s
    have recover : s=algebraMap Λ S g*d-d := by
      rw [←sub_one_mul]
      dsimp [d]
      rw [←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr ne),one_mul]
    conv_lhs => rw [recover]
    rw [TensorProduct.sub_tmul,same,sub_self]
  apply subsingleton_of_forall_eq 0
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul s x => exact killed s x
  | add x y hx hy => rw [hx,hy,add_zero]

end DimensionGrowth.EndpointOrthogonality
