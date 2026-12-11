/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedBlocks
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.GeometricallyUnibranch

/-! The graded pieces of a global lisse representation computed on a
nonempty open of a geometrically unibranch irreducible scheme descend
with their original matrices and their rational continuity. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

variable {X : Scheme.{0}} [IrreducibleSpace X] (hX : IsGeometricallyUnibranch X) (U : X.Opens) [Nonempty U]
local instance : ConnectedSpace X := IrreducibleSpace.connectedSpace X
local instance : ConnectedSpace U.toScheme := connectedSpace_opens_of_irreducibleSpace X U
variable (u : GeometricPoint U.toScheme) (x : GeometricPoint X)
    (P : finiteEtaleFiberFunctor (u.map U.ι) ≅ finiteEtaleFiberFunctor x)
local notation "φ" => (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap U.ι u).toMonoidHom

include hX in
/-- A grading which is upper triangular on the open is upper triangular
at every element of the full arithmetic fundamental group. -/
theorem gradedUpper_of_denseOpen {E : Type*} [Field E] {r : ℕ}
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E) (δ : Fin r → ℤ)
    (upper : ∀ h, IsGradedUpper δ (ρ ((φ) h)).val) : ∀ g, IsGradedUpper δ (ρ g).val := by
  have onto : Function.Surjective (φ) := (etaleFundamentalGroupMulEquiv P).surjective.comp
    (surjective_etaleFundamentalGroupMap_opensι_of_isGeometricallyUnibranch X hX U u)
  intro g
  obtain ⟨h,rfl⟩ := onto g
  exact upper h

include hX in
/-- Each matrix block read from the full representation on the open
extends to the same matrix block on X. The entry map may incorporate
extension of the coefficient field, conjugation, and reindexing. -/
theorem extend_denseOpenMonodromyBlock {ℓ : ℕ} [Fact ℓ.Prime] {E L : Type*} [Field E]
    [Field L] [Algebra ℚ_[ℓ] L] {d r s : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] L)
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E) (entry : GL (Fin r) E → Matrix (Fin s) (Fin s) L)
    (τ : EtaleFundamentalGroup U.toScheme u →* GL (Fin s) L) (ct : Continuous (restrictScalarsRep b τ))
    (onOpen : ∀ h, (τ h).val = entry (ρ ((φ) h))) :
    ∃ σ : EtaleFundamentalGroup X x →* GL (Fin s) L, σ.comp (φ) = τ ∧
      Continuous (restrictScalarsRep b σ) ∧ ∀ g, (σ g).val = entry (ρ g) := by
  let p := φ
  have onto : Function.Surjective p := (etaleFundamentalGroupMulEquiv P).surjective.comp
    (surjective_etaleFundamentalGroupMap_opensι_of_isGeometricallyUnibranch X hX U u)
  have eq (h : EtaleFundamentalGroup U.toScheme u) : (τ h).val = entry (ρ (p h)) := onOpen h
  have ker : p.ker ≤ τ.ker := by
    intro h hh
    apply Units.ext
    change (τ h).val = _
    rw [eq,show p h = 1 from hh,←p.map_one,←eq,map_one]
  let σ := p.liftOfSurjective onto ⟨τ,ker⟩
  have fac (h) : σ (p h) = τ h := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ h
  refine ⟨σ,MonoidHom.ext fac,?_,fun g ↦ ?_⟩
  · have cp : Continuous p := (continuous_etaleFundamentalGroupMulEquiv P).comp (etaleFundamentalGroupMap U.ι u).continuous
    apply (Topology.IsQuotientMap.of_surjective_continuous onto cp).continuous_iff.mpr
    refine ct.congr fun h ↦ ?_
    exact congrArg (Units.map (restrictScalarsMonoidHom b s)) (fac h).symm
  · obtain ⟨h,rfl⟩ := onto g
    exact (congrArg Units.val (fac h)).trans (eq h)

end DimensionGrowth
