/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationCoverEuler
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameGaloisKernel
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
import Mathlib.FieldTheory.Galois.Infinite

/-! The compact and ramification calculations for every coset action use a
single Galois extension, chosen as the fixed field of the full residual
representation kernel. This choice ensures that the coset covers are étale
on the original open, even for subgroups that are not normal. -/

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
local notation "ρ" => extendLattice (S) Q.ρ
local notation "res" N:arg => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) N)
variable (D : DescendedCurveCohomology Q)

include D in
/-- The same level which computes all conductors can be taken to have precisely
the kernel of the given full residual system. -/
theorem DescendedCurveCohomology.exists_faithfulConductorCover :
    ∃ C : CommonConductorCover Q, (res C.N).ker = (ρ).ker := by
  have : Finite ((S) ⊗[Q.R] Q.V) := Module.finite_of_finite (S)
  have op : IsOpen ((ρ).ker : Set (GeometricGroup (Alg k))) := by
    have eq : ((ρ).ker : Set (GeometricGroup (Alg k))) = ⋂ v, {g | (ρ) g v = v} := by
      ext g
      change (ρ) g = 1 ↔ _
      rw [LinearMap.ext_iff,Set.mem_iInter]
      rfl
    rw [eq]
    exact isOpen_iInter_of_finite D.continuous
  let H : ClosedSubgroup (GeometricGroup (Alg k)) := ⟨(ρ).ker,(ρ).ker.isClosed_of_isOpen op⟩
  let M := IntermediateField.fixedField H.toSubgroup
  have fix : M.fixingSubgroup = (ρ).ker := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional (F₀) M := (InfiniteGalois.isOpen_iff_finite M).mp (fix ▸ op)
  have : H.toSubgroup.Normal := inferInstanceAs (ρ).ker.Normal
  let N : FiniteGaloisIntermediateField (F₀) (Ω) := { M with finiteDimensional := inferInstance, isGalois := inferInstance }
  have ker : (res N).ker = (ρ).ker := (IntermediateField.restrictNormalHom_ker M).trans fix
  choose w nw hw using fun x : P ↦ normalizeAt (parameterPlace x.val) (parameterPlace_surjective x.val)
    ((Q.O x).comap (algebraMap N (Ω))) (levelAbove (Q.O x) N (parameterPlace x.val) (D.above x))
  exact ⟨⟨N,w,nw,fun x ↦ (hw x).symm,ker.le⟩,ker⟩

variable (C : CommonConductorCover Q)
local notation "G" => Gal(C.N/(F₀))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "x₀" => curveGeometricGenericPoint (Alg k) D.u
local notation "π₀" => curveGenericMonodromy (Alg k) D.u

/-- A connected finite étale cover of the original open, with its geometric
generic sheets equipped with the actual coset action through field restriction. -/
structure SubgroupPermutationCover (H : Subgroup (G)) where
  cover : FiniteEtaleOver (U)
  connected : ConnectedSpace cover.left
  sheets : (finiteEtaleFiberFunctor (x₀)).obj cover ≃ (G) ⧸ H
  equivariant : ∀ (g : GeometricGroup (Alg k)) t, sheets ((π₀) g • t) = (res C.N) g • sheets t

/-- Every subgroup, including a nonnormal one, gives such a cover on the very
same open. The common Galois group need only descend to the open. -/
theorem exists_subgroupPermutationCover
    (descends : (π₀).toMonoidHom.ker ≤ (res C.N).ker) (H : Subgroup (G)) :
    Nonempty (SubgroupPermutationCover D C H) := by
  let p := (π₀).toMonoidHom
  let b := QuotientGroup.quotientKerEquivOfSurjective p (curveGenericMonodromy_surjective (Alg k) D.u)
  let q := (QuotientGroup.lift p.ker (res C.N) descends).comp b.symm.toMonoidHom
  have fac (g : GeometricGroup (Alg k)) : q ((π₀) g) = (res C.N) g := by
    change QuotientGroup.lift p.ker (res C.N) descends (b.symm (p g)) = _
    rw [← show b (QuotientGroup.mk g) = p g from rfl,b.symm_apply_apply]
    rfl
  have cts : Continuous q := (curveGenericMonodromy_isQuotientMap (Alg k) D.u).continuous_iff.mpr <| by
    simpa only [Function.comp_def,fac] using (InfiniteGalois.restrictNormalHom_continuous C.N.toIntermediateField)
  let X := (G) ⧸ H
  let := MulAction.compHom X q
  have openStab (a : X) : IsOpen (MulAction.stabilizer (EtaleFundamentalGroup (U) (x₀)) a : Set (EtaleFundamentalGroup (U) (x₀))) := by
    change IsOpen (q ⁻¹' (MulAction.stabilizer (G) a : Set (G)))
    exact (isOpen_discrete (MulAction.stabilizer (G) a : Set _)).preimage cts
  obtain ⟨B,e,he⟩ := exists_finiteEtaleOver_fiber_equiv (x₀) X openStab
  have eq (g : GeometricGroup (Alg k)) (t) : e ((π₀) g • t) = (res C.N) g • e t := by
    have h : e ((π₀) g • t) = q ((π₀) g) • e t := he ((π₀) g) t
    rwa [fac] at h
  refine ⟨⟨B,?_,e,eq⟩⟩
  apply connectedSpace_left_of_isPretransitive (x₀) B (e.symm (QuotientGroup.mk 1))
  intro y
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (e y)
  obtain ⟨a,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F₀) (K₁ := C.N) (Ω) g
  refine ⟨(π₀) a,e.injective ?_⟩
  rw [eq,e.apply_symm_apply,←hg]
  exact congrArg QuotientGroup.mk (mul_one _)

/-- A single finite field and its normalized places support the entire family of
connected quotient covers, simultaneously for every subgroup. -/
theorem DescendedCurveCohomology.exists_commonSubgroupPermutationCovers :
    ∃ C : CommonConductorCover Q, (res C.N).ker = (ρ).ker ∧
      ∀ H : Subgroup (Gal(C.N/(F₀))), Nonempty (SubgroupPermutationCover D C H) := by
  obtain ⟨C,h⟩ := D.exists_faithfulConductorCover
  exact ⟨C,h,exists_subgroupPermutationCover D C (h ▸ D.unramified)⟩


end DimensionGrowth.Fourier
