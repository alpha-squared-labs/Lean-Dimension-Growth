/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckStalk
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularKernelWeightCriterion
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkNaturality
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoinducedWeights

/-! A finite cyclic character coinduced to the common Galois group is the
weight kernel of the actual geometric deck operator on the base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "V₀" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local notation "η" => curveGeometricGenericPoint (Alg k) D.u
local notation "pt" => Scheme.pointSmallEtale (η).hom
local notation "sh" => (finiteEtaleFiberFunctor (η)).obj B.cover
local notation "G" => Gal(C.N/RatFunc (Alg k))
variable (S : Type) [Field S] (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N)) (χ : H →* Sˣ)
namespace SubgroupPermutationCover
local notation "oa" => regularOpenAction D C B
local notation "aut" g:arg => (Aut.unitsEndEquivAut B.cover) ((oa).toHomUnits g)
local notation "d" g:arg => (finiteEtaleToEtale (U)).mapIso (aut g).asIso
local notation "δ" g:arg => (finiteEtaleFiberFunctor (η)).map ((oa) g).asHom
local notation "M" => ModuleCat.{0} S
local notation "L" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "Y" => (show Sheaf (U).smallEtaleTopology (M) from (etaleModuleDirectImage B.cover.hom S).obj (L))
local notation "deck" g:arg => (show (Y) ⟶ (Y) from schemeConstantDeck (V₀) S (coverDeckSchemeIso (V₀) (d g)) (MorphismProperty.Over.w (d g).hom))
local notation "W" => regularCharacterWeights D C B H χ
local notation "st" => (pt).sheafFiber (A := M)
local notation "e" => regularDirectStalk S D C B
local notation "coind" => Representation.coindV H.subtype (characterLine χ)
local notation "hDiff" h:arg => (show (Y) ⟶ (Y) from deck (h : G)) - (χ h : S) • 𝟙 (Y)
local notation "K" h:arg => kernel (hDiff h)
private def restrictCoordinateEquiv {R V W' : Type*} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup W'] [Module R W'] (b : V ≃ₗ[R] W') (L₁ : Submodule R V) (L₂ : Submodule R W')
    (h : ∀ v, v ∈ L₁ ↔ b v ∈ L₂) : L₁ ≃ₗ[R] L₂ :=
  b.ofSubmodules L₁ L₂ (by
    apply SetLike.ext
    intro w
    rw [Submodule.mem_map_equiv,h,b.apply_symm_apply])

private theorem restrictCoordinateEquiv_val {R V W' : Type*} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup W'] [Module R W'] (b : V ≃ₗ[R] W') (L₁ : Submodule R V) (L₂ : Submodule R W')
    (h : ∀ v, v ∈ L₁ ↔ b v ∈ L₂) (v : L₁) :
    (restrictCoordinateEquiv b L₁ L₂ h v).val = b v.val := rfl

def regularKernelWeightEquiv (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x) :
    ((st).map (hDiff h)).hom.ker ≃ₗ[S] (W) :=
  restrictCoordinateEquiv (e) _ _ (regularDeckKernelMem_iff D C B S H χ h generator)

theorem regularKernelWeightEquiv_val (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x)
    (v : ((st).map (hDiff h)).hom.ker) :
    (regularKernelWeightEquiv D C B S H χ h generator v).val = (e) v.val :=
  restrictCoordinateEquiv_val (e) _ _ (regularDeckKernelMem_iff D C B S H χ h generator) v

/-- A coordinate description of a kernel vector space, formulated on abstract
modules before specializing to the geometric stalk. -/
private def readKernelWeights {R A J' X I' : Type*} [Field R] [AddCommGroup A] [Module R A]
    [AddCommGroup J'] [Module R J'] [AddCommGroup X] [Module R X]
    (K' : Submodule R J') (weights : Submodule R (I' → R))
    (inc : X →ₗ[R] J') (read : J' ≃ₗ[R] (I' → R))
    (k₀ : X ≃ₗ[R] K') (r : K' ≃ₗ[R] weights) (u : A ≃ₗ[R] weights)
    (ik : ∀ x, (k₀ x).val = inc x) (ir : ∀ z, (r z).val = read z.val) :
    { b : A ≃ₗ[R] X // ∀ a, read (inc (b a)) = (u a).val } := by
  refine ⟨u.trans (r.symm.trans k₀.symm),?_⟩
  intro a
  let z := r.symm (u a)
  change read (inc (k₀.symm z)) = _
  rw [←ik,k₀.apply_symm_apply,←ir]
  exact congrArg Subtype.val (r.apply_symm_apply _)

abbrev regularFibreModel {R A V X I : Type*} [Field R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]
    (ι : X →ₗ[R] V) (read : V ≃ₗ[R] (I → R)) (u : A → (I → R)) :=
  {b : A ≃ₗ[R] X // ∀ a, read (ι (b a)) = u a}

section General
variable {Z : Scheme.{0}} {R : Type} [Field R] (x : GeometricPoint Z)
  (Y₀ : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) (f : Y₀ ⟶ Y₀)
local notation "atPt" => (Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} R)

/-- Taking the geometric kernel and restricting its stalk coordinates to the
weight subspace are compatible with its original sheaf inclusion. -/
private def geometricWeightModel {A₀ I₀ : Type} [AddCommGroup A₀] [Module R A₀]
    (weights : Submodule R (I₀ → R)) (read : (atPt).obj Y₀ ≃ₗ[R] (I₀ → R))
    (r : ((atPt).map f).hom.ker ≃ₗ[R] weights) (u : A₀ ≃ₗ[R] weights)
    (ir : ∀ z, (r z).val = read z.val) :
    regularFibreModel (R := R) (A := A₀) (V := (atPt).obj Y₀) (X := (atPt).obj (kernel f)) (I := I₀)
      ((atPt).map (kernel.ι f)).hom read (fun a ↦ (u a).val) :=
  readKernelWeights (R := R) (A := A₀) (J' := (atPt).obj Y₀) (X := (atPt).obj (kernel f)) (I' := I₀)
    ((atPt).map f).hom.ker weights ((atPt).map (kernel.ι f)).hom read
    (geometricKernelStalk (A := Y₀) (B := Y₀) R x f) r u
    (geometricKernelStalk_val (A := Y₀) (B := Y₀) R x f) ir
end General

/-- The actual kernel stalk realizes the coinduced representation; its
inclusion has the prescribed sheet coordinates. -/
def coinducedWeightKernelStalkModel (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x) :
    regularFibreModel (R := S) (A := coind) (V := (st).obj (Y)) (X := (st).obj (K h)) (I := sh)
      ((st).map (kernel.ι (hDiff h))).hom (e) (fun a ↦ (coinducedRegularWeightEquiv D C B H χ a).val) :=
  geometricWeightModel (R := S) (A₀ := coind) (I₀ := sh) (η) (Y) (hDiff h) (W) (e)
    (regularKernelWeightEquiv D C B S H χ h generator) (coinducedRegularWeightEquiv D C B H χ)
    (regularKernelWeightEquiv_val D C B S H χ h generator)
end SubgroupPermutationCover
end DimensionGrowth.Fourier
