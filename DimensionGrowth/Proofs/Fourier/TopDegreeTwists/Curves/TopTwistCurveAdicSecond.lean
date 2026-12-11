/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveTwoPowerDegree
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCyclicDegreeAction
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierRegularCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierAdicStalk
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactRestrictionCohomologyAction
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDualEvaluation
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! On a geometrically integral additive torsor over a curve the original
character specialization of the inverse limit of the genuine compact
second cohomology groups vanishes. The argument computes all finite
levels with their actual transition maps. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [IsDomain A] [Algebra k A] (r : A)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "Z" => siteObject k r et
local notation "Λ" => Integral k

section Tower
variable {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]

/-- Finite-level compact cohomology as a module over the integral group ring. -/
abbrev topTwistAdicLevel (n i : ℕ) : ModuleCat.{0} Λ :=
  (ModuleCat.restrictScalars (modPow k n)).obj
    (moduleCohomology ((extensionByZero j (Level k n)).obj (levelSheaf r et n)) i)

/-- Reduction of the character sheaves supplies the transition on compact cohomology. -/
def topTwistAdicTransition (n i : ℕ) : topTwistAdicLevel (k:=k) r j (n+1) i ⟶ topTwistAdicLevel (k:=k) r j n i := by
  let q := reduce k n.le_succ
  let a := changeCharacterSheaf q r et _ _ (change_universal k _)
  let m := moduleCohomologyMap q (extendCoefficientMap j q a) i
  exact ModuleCat.ofHom (X:=topTwistAdicLevel (k:=k) r j (n+1) i) (Y:=topTwistAdicLevel (k:=k) r j n i) {
    toFun := fun x ↦ m x
    map_add' := m.map_add
    map_smul' := fun u x ↦ (m.map_smulₛₗ (modPow k (n+1) u) x).trans
      (congrArg (fun s : Level k n ↦ s • m x) (DFunLike.congr_fun (reduce_comp_modPow k n.le_succ) u)) }

/-- The two-adic tower on the specified compactification. -/
def topTwistAdicDiagram (i : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} Λ :=
  Functor.ofOpSequence (X:=fun n ↦ topTwistAdicLevel (k:=k) r j n i) (fun n ↦ topTwistAdicTransition (k:=k) r j n i)

end Tower

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
  (D : K[X]) (nz : D≠0) (g : Spec (.of A) ⟶ parameterOpen D) [IsFinite g] [Etale g]
  [IsDomain (Cover k r)]
local notation "c" => parameterCompactification K D
local notation "j" => (g ≫ (c).j).toNormalization
include nz

/-- With the universal regular character at precision n the whole
additive compact second group is cyclic of order 2ⁿ. -/
def topTwistCurve_universalSecondDegree (n : ℕ) :
    moduleCohomology ((extensionByZero j (Level k n)).obj (levelSheaf r et n)) 2 ≃+ ZMod (2^n) := by
  let R := ZMod (2^n)
  let h : (Z).left ⟶ parameterOpen D := (Z).hom ≫ g
  have : Etale (Z).hom := (Z).prop
  let b := (finiteEtale_fibre k A r).2.some
  letI : Module.Finite A (Cover k r) := Module.Finite.of_basis b
  have : IsFinite (Z).hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsIntegral (Z).left := inferInstanceAs (IsIntegral (Spec (.of (Cover k r))))
  have : IsFinite h := inferInstanceAs (IsFinite ((Z).hom ≫ g))
  have : Etale h := inferInstanceAs (Etale ((Z).hom ≫ g))
  let split := finiteEtaleBasisSheets et b
  let sur := split.choose_spec.choose_spec.choose
  let sheet := split.choose_spec.choose_spec.choose_spec.choose
  let enum := split.choose_spec.choose_spec.choose_spec.choose_spec
  have df := integralParameterCurve_finiteBoundary D nz (Y:=(Z).left) h
  have : IsFinite (h ≫ (c).j).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D h
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D (U:=(Z).left) h
  exact (compactRestrictionCohomologyEquiv j (algebraMap R (Level k n)) (regularCharacterSheafIso r et R) 2).trans
    ((integralParameterCurve_permutationShapiro D g Z sur sheet enum R 2).trans
      (geometricCurve_compactTwoPowerDegree ((h ≫ (c).j).fromNormalization ≫ (c).p) dim (h ≫ (c).j).toNormalization n))

/-- Every deck scalar fixes the inverse limit. This does not require the
chosen finite-level generators to form a compatible family. -/
theorem topTwistCurve_adicSecond_fixed (odd : ringChar k≠2) (a : k)
    (x : ↑(limit (topTwistAdicDiagram (k:=k) r j 2))) : universal k ℤ_[2] a • x=x := by
  let F := topTwistAdicDiagram (k:=k) r j 2
  apply Concrete.limit_ext F
  intro t
  refine ((limit.π F t).hom.map_smul (universal k ℤ_[2] a) x).trans ?_
  let n := t.unop
  let y := limit.π F t x
  let z : moduleCohomology ((extensionByZero j (Level k n)).obj (levelSheaf r et n)) 2 := y
  change modPow k n (universal k ℤ_[2] a) • z=z
  rw [show modPow k n (universal k ℤ_[2] a)=universal k (ZMod (2^n)) a from change_universal k _ a]
  exact twoPowerCyclic_character_fixed (topTwistCurve_universalSecondDegree (k:=k) r D nz g n) _ odd a z

/-- Original two-adic nontrivial character specialization of the full
integral compact cohomology group in degree two. -/
theorem topTwistCurve_adicSecond_vanish (odd : ringChar k≠2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (topTwistAdicDiagram (k:=k) r j 2))) := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  have moved : specialize k ι ψ (universal k ℤ_[2] a)≠1 := by
    rw [specialize_universal]
    intro eq
    apply ha
    simpa only [twoAdicLift_apply,map_one] using congrArg ι eq
  exact extendScalars_zero_of_fixedScalar (specialize k ι ψ) _ moved (topTwistCurve_adicSecond_fixed (k:=k) r D nz g odd a)

end DimensionGrowth
