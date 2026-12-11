/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPunctureFibre

/-! All punctures of a nonnormal quotient are counted on the original
compactification. Both Euler formulas cancel the tame terms globally, leaving
the single comparison of geometric and arithmetic different degrees. -/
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

/-- Reindex a prescribed inverse image by the points marking its base. -/
@[expose] def markedBoundaryFibreEquiv {X Y P : Type} {pred : X → Prop} {outside : Y → Prop}
    (f : X → Y) (e : P ≃ {y : Y // outside y}) (pull : ∀ x, outside (f x) ↔ pred x) :
    (Σ p : P, {x : X // f x = (e p).val}) ≃ {x : X // pred x} := by
  let label (u : Σ p : P, {x : X // f x = (e p).val}) : {x : X // pred x} :=
    ⟨u.2.val,(pull _).mp (u.2.property.symm ▸ (e u.1).property)⟩
  apply Equiv.ofBijective label
  constructor
  · rintro ⟨p,x,hx⟩ ⟨q,y,hy⟩ eq
    have xy : x = y := congrArg Subtype.val eq
    have pq : p = q := e.injective (Subtype.ext (hx.symm.trans ((congrArg f xy).trans hy)))
    subst q
    subst y
    rfl
  · rintro ⟨x,hx⟩
    let y : {y : Y // outside y} := ⟨f x,(pull _).mpr hx⟩
    exact ⟨⟨e.symm y,x,congrArg Subtype.val (e.apply_symm_apply y).symm⟩,rfl⟩

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T}
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "S" => IsLocalRing.ResidueField Q.R
local notation "ρ" => extendLattice (S) Q.ρ
local notation "res" N:arg => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) N)
variable (D : DescendedCurveCohomology Q)

variable (C : CommonConductorCover Q)
variable (J : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
variable (B : SubgroupPermutationCover D C J)
local notation "G" => Gal(C.N/(F₀))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local instance : ConnectedSpace B.cover.left := B.connected
local instance : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance : IsIntegral (binaryProjectiveLine (Alg k)) := lineIntegral (Alg k)
local instance : IsProper (projToSpecCoeff (Alg k) 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _
local instance : Smooth (projToSpecCoeff (Alg k) 1) := smooth_projToSpecCoeff _ _
local instance : IsCurve (Alg k) (projToSpecCoeff (Alg k) 1) := { topologicalKrullDim_eq_one := lineDimension _ }


local notation "z₀" p:arg => (D.boundary p).val
local notation "X₀" => ((G) ⧸ J)
local notation "Dₚ" p:arg => (C.w p).valuationSubring.decompositionSubgroup (F₀)
local notation "Orb" p:arg => Quotient (MulAction.orbitRel (Dₚ p) (X₀))
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)

/-- The whole boundary of the chosen compactification, with each point
labelled by its original puncture. -/
@[expose] def SubgroupPermutationCover.boundaryFibres :
    (Σ p : P, {x : Z.Vb // Z.fb x = z₀ p}) ≃ {x : Z.Vb // x ∉ Set.range Z.j} := by
  have eq := preimage_opensRange_eq_of_comp_eq (Alg k) (projToSpecCoeff (Alg k) 1)
    D.u B.cover.hom Z.q Z.j Z.fb Z.w Z.hq
  have pre (x : Z.Vb) : Z.fb x ∈ Set.range D.u ↔ x ∈ Set.range Z.j := SetLike.ext_iff.mp eq x
  exact markedBoundaryFibreEquiv (f := fun x : Z.Vb ↦ Z.fb x) D.boundary (fun x ↦ not_congr (pre x))

theorem SubgroupPermutationCover.boundaryFibres_apply (p : P) (x : {x : Z.Vb // Z.fb x = z₀ p}) :
    (B.boundaryFibres D C J Z ⟨p,x⟩).val = x.val := rfl

/-- Counting the geometric boundary by its labelled decomposition orbits. -/
theorem SubgroupPermutationCover.boundaryCard_eq_orbits :
    Nat.card {x : Z.Vb // x ∉ Set.range Z.j} = ∑ p : P, Nat.card (Orb p) := by
  obtain ⟨_,_,points⟩ := B.punctureBranches D C J Z
  let e (p : P) := Classical.choose (points p)
  have (p : P) : Finite {x : Z.Vb // Z.fb x = z₀ p} := Finite.of_equiv _ (e p).symm
  rw [← Nat.card_congr (B.boundaryFibres D C J Z), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun p _ ↦ Nat.card_congr (e p))

end DimensionGrowth.Fourier
