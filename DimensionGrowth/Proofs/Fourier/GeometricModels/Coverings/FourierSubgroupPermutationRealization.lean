/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCoinducedSheetLocalSystem
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationEulerWithSwan
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveTopCohomology
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor

/-! The generic coset permutation representation realizes the actual small-coefficient
direct image on the original punctured line, including nonnormal subgroup quotients. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped IntermediateField TensorProduct Classical ENNReal WithZero
namespace DimensionGrowth.Fourier
open Stacks.Curves Stacks.EtaleCohomology EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections EtaleBaseChange EllipticArtinSchreier ArtinSchreierInfinity
open Stacks.AlgebraicGeometry.ProjPolyChart FixedSquareEllipticOpen CurveRamification
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T}
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "S" => IsLocalRing.ResidueField Q.R
local notation "res" N:arg => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) N)
variable (D : DescendedCurveCohomology Q)

variable (C : CommonConductorCover Q)
variable (J : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
variable (B : SubgroupPermutationCover D C J)
local notation "G" => Gal(C.N/(F₀))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "x₀" => curveGeometricGenericPoint (Alg k) D.u
local notation "X₀" => ((G) ⧸ J)
local notation "A₀" => sheetPermutationAction (S) (G) (X₀)
local notation "V₀" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local notation "M₀" => ModuleCat.{0} (S)
local notation "const₀" => (constantSheaf (Scheme.smallEtaleTopology (U)) (M₀)).obj (ModuleCat.of (S) (S))
local notation "perm₀" => (coverDirectImage (M₀) (V₀)).obj ((const₀).over (V₀))
local notation "Hc" i:arg => (fourierCompactModuleFunctor D.u (S) i).obj (perm₀)
local instance permutationRealizationConnected : ConnectedSpace B.cover.left := B.connected

local notation "σ₀" => (show Representation (S) (GeometricGroup (Alg k)) ((X₀) → (S)) from (A₀).comp (res C.N))
local notation "site" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "baseX" => (site).obj (U) (BigEtaleSite.contains_ofSet _ (Set.mem_singleton (U)))
local notation "dictionary" => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site) (baseX) (x₀) (S)
local notation "M" L:arg => (dictionary).functor.obj ⟨liftedResidualSystem (L).F,(L).lisse⟩
local notation "π₀" => curveGenericMonodromy (Alg k) D.u

/-- The sheaf of any realization of the coset action is isomorphic, over its
original finite residue field, to the direct image of the constant rank-one sheaf. -/
def SubgroupPermutationCover.realizationIso (A : GenericCurveLocalSystem (Alg k) D.u (σ₀)) : A.F ≅ (perm₀) := by
  let e : (M A).obj.obj.obj.V ≃ₗ[S] ((finiteEtaleFiberFunctor (x₀)).obj B.cover → (S)) := A.linearFibre.symm.trans
    (LinearEquiv.piCongrLeft' (S) (fun _ ↦ (S)) B.sheets.symm)
  have he (γ : EtaleFundamentalGroup (U) (x₀)) (b : (M A).obj.obj.obj.V)
      (t : (finiteEtaleFiberFunctor (x₀)).obj B.cover) :
      e (((M A).obj.obj.obj.ρ γ).asHom.hom b) t = e b (γ⁻¹ • t) := by
    obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective (Alg k) D.u γ
    obtain ⟨v,rfl⟩ := A.linearFibre.surjective b
    rw [← A.linearEquivariant]
    change A.linearFibre.symm (A.linearFibre (((A₀).comp (res C.N)) g v)) (B.sheets t) =
      A.linearFibre.symm (A.linearFibre v) (B.sheets (((π₀) g)⁻¹ • t))
    rw [A.linearFibre.symm_apply_apply,A.linearFibre.symm_apply_apply]
    change v (((res C.N) g)⁻¹ • B.sheets t) = v (B.sheets (((π₀) g)⁻¹ • t))
    simpa only [map_inv] using congrArg v (B.equivariant g⁻¹ t).symm
  let big : liftedResidualSystem A.F ≅ liftedResidualSystem (perm₀) := A.representationSheafIso.symm ≪≫ representedPermutationSheafIso B.cover (S) (x₀)
    (B.sheets.symm (QuotientGroup.mk 1)) (M A) e he
  exact (sheafCompose (U).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (S))).preimageIso big

/-- All compact ranks, in their original coefficients, are the direct-image ranks. -/
theorem SubgroupPermutationCover.realizationCompactRank (A : GenericCurveLocalSystem (Alg k) D.u (σ₀)) (i : ℕ) :
    finrank (S) ((fourierCompactModuleFunctor D.u (S) i).obj A.F) = finrank (S) (Hc i) :=
  ((fourierCompactModuleFunctor D.u (S) i).mapIso
    (SubgroupPermutationCover.realizationIso D C J B A)).toLinearEquiv.finrank_eq

/-- Riemann–Hurwitz computes the Euler invariant of a generic coset realization. -/
theorem SubgroupPermutationCover.realizationCompactEuler [NeZero (2 : Alg k)]
    (A : GenericCurveLocalSystem (Alg k) D.u (σ₀))
    (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom) :
    A.compactEuler = (J.index : ℤ) * (2 - (P.card : ℤ)) -
      ∑ x ∈ Z.finite_compl.toFinset, ((differentMultiplicity Z.fb x : ℤ) + 1 - index Z.fb x) := by
  unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
  simp only [SubgroupPermutationCover.realizationCompactRank D C J B A]
  exact SubgroupPermutationCover.compactEuler D C J B Z

include B in
/-- The Euler–Poincaré identity for every realization of the coset representation,
with the absolute Swan conductor at each of the original punctures. -/
theorem SubgroupPermutationCover.realizationEulerPoincare [NeZero (2 : Alg k)]
    (A : GenericCurveLocalSystem (Alg k) D.u (σ₀)) :
    letI := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  classical
  let := Fintype.ofEquiv P D.boundary
  let := Fintype.ofFinite (X₀)
  have dim : finrank (S) ((X₀) → (S)) = J.index := by
    rw [Module.finrank_pi,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  have num : Nat.card (punctures (Alg k) D.u) = P.card := by
    rw [← Nat.card_congr D.boundary,Nat.card_eq_fintype_card,Fintype.card_coe]
  let sw (x : P) := (coefficientSwan (F := F₀) («S» := S) (V := (X₀) → (S)) (Q.O x) (σ₀)).toReal
  have sums := Fintype.sum_equiv D.boundary sw (fun y ↦ sw (D.boundary.symm y))
    (fun x ↦ by rw [D.boundary.symm_apply_apply])
  unfold GenericCurveLocalSystem.eulerPoincare GenericCurveLocalSystem.compactEuler moduleCurveEuler
  rw [dim,num]
  simp only [SubgroupPermutationCover.realizationCompactRank D C J B A,Int.cast_add,Int.cast_sub,
    Int.cast_natCast]
  exact (B.euler_withSwan D C J).trans (congrArg (_ - ·) sums)

end DimensionGrowth.Fourier
