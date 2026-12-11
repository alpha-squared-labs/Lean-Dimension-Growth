/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightZeroCharacterTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure

/-! A degreewise generic realizability statement for a torsion compact
diagram gives one open for every degree, by the amplitude of the fixed
compactification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {X S : Scheme.{0}} [CompactSpace S] [IrreducibleSpace S]
  (g : X ⟶ S) (J : CompactificationOf (Over.mk g))
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
  (kill : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
  (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" U:arg i:arg => (D ⋙ lowerShriekHomology (O) g J (i)) ⋙ etaleModuleInverseImage (O) (U).ι
local notation "good" U:arg y:arg i:arg => FiniteLissePrecisionAt ι ψ (y) (row U i) ∧
  isRealizableCharacterTower ι ψ (y) ((U).ι ≫ f) (row U i)

include kill in
/-- An open for each nonnegative degree gives a single open covering
all integral degrees of the compact order diagram. -/
theorem compactOrderRows_commonFiniteAmplitudeOpen
    (one : ∀ i : ℕ, ∃ V : S.Opens, (V : Set S).Nonempty ∧ ∀ U : S.Opens, U ≤ V →
      ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme →
        ∀ y : GeometricPoint U.toScheme, good U y i) :
    ∃ V : S.Opens, (V : Set S).Nonempty ∧ ∀ U : S.Opens, U ≤ V →
      ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme →
        ∀ (y : GeometricPoint U.toScheme) (i : ℤ), good U y i := by
  classical
  obtain ⟨m,amp⟩ := exists_isZero_lowerShriekHomology_of_nsmul_id_eq_zero (O) g J
  choose V ne onV using fun i : Fin (m+1) ↦ one i
  let A := ⨅ i, V i
  have : Nonempty S := IrreducibleSpace.toNonempty
  have hA : genericPoint S ∈ A := by
    change genericPoint S ∈ ((⨅ i, V i : S.Opens) : Set S)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i ↦ ((genericPoint_spec S).mem_open_set_iff (V i).isOpen).mpr (by simpa using ne i)
  refine ⟨A,⟨_,hA⟩,fun U sub _ uni y i ↦ ?_⟩
  by_cases h : i < 0 ∨ (m:ℤ) < i
  · apply zeroCharacterTower_realizable ι ψ uni y (U.ι ≫ f)
    intro t
    obtain ⟨n,pos,z⟩ := kill t
    exact (etaleModuleInverseImage (O) U.ι).map_isZero (amp (D.obj t) n pos z i h)
  · obtain ⟨r,rfl⟩ : ∃ r : ℕ, i = r := ⟨i.toNat,by omega⟩
    let t : Fin (m+1) := ⟨r,by omega⟩
    exact onV t U (sub.trans (iInf_le V t)) uni y

end DimensionGrowth.Deligne
