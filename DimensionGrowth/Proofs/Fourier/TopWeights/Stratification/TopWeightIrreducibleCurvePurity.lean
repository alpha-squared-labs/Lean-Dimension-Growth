/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightGradedPrincipalPiece
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightAbsoluteIrreducibility
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearIotaRealPurity

/-! All absolutely irreducible factors of a realizable polynomial
are pure on a smooth affine test curve. The complementary representation
for a given factor consists of the other factors and the real companion. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

private theorem remainingBlockRepresentation {Γ E : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Field E] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] E] {l : ℕ} (b : Module.Basis (Fin l) ℚ_[ℓ] E)
    {J : Type*} (r : J → ℕ) (σ : (t : J) → Γ →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep b (σ t))) {m : ℕ} (τ : Γ →* GL (Fin m) E)
    (cτ : Continuous (restrictScalarsRep b τ)) (S : Finset J) :
    ∃ (s : ℕ) (ξ : Γ →* GL (Fin s) E), Continuous (restrictScalarsRep b ξ) ∧
      ∀ g, (ξ g).val.charpoly = (∏ t ∈ S, (σ t g).val.charpoly) * (τ g).val.charpoly := by
  classical
  let : TopologicalSpace E := leftMulMatrixTopology b
  have : IsTopologicalRing E := isTopologicalRing_leftMulMatrixTopology b
  induction S using Finset.induction_on with
  | empty => exact ⟨m,τ,cτ,fun _ ↦ by simp⟩
  | @insert t S out ih =>
    obtain ⟨s,ξ,cξ,pol⟩ := ih
    refine ⟨_,sumRep (σ t) ξ,(continuous_iff_continuous_restrictScalarsRep b _).mp (continuous_sumRep
      ((continuous_iff_continuous_restrictScalarsRep b _).mpr (ct t))
      ((continuous_iff_continuous_restrictScalarsRep b _).mpr cξ)),fun g ↦ ?_⟩
    rw [sumRep_val,charpoly_sumSplitting_blockDiag,pol,Finset.prod_insert out,mul_assoc]

/-- Each absolutely irreducible factor of a family with a common real
companion is pure throughout a smooth geometrically connected affine curve.
The test of irreducibility takes place in one fixed algebraically closed
extension of the coefficient field. -/
theorem irreducibleCoefficientBlocks_curvePurity {k : Type} [Field k] [Fintype k]
    {C : Scheme.{0}} [IsNoetherian C] [ConnectedSpace C] [IsAffine C] (f : C ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
    (y : GeometricPoint C) {ℓ : ℕ} [Fact ℓ.Prime] (hp : ℓ ≠ ringChar k)
    {E D : Type} [Field E] [Algebra ℚ_[ℓ] E] [Field D] [IsAlgClosed D] [Algebra E D]
    {l : ℕ} (b : Module.Basis (Fin l) ℚ_[ℓ] E) {J : Type} [Fintype J] (r : J → ℕ)
    (σ : (t : J) → EtaleFundamentalGroup C y →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep b (σ t))) (irr : ∀ t, IsIrreducibleAfterScalarExtension D (σ t))
    {s : ℕ} (τ : EtaleFundamentalGroup C y →* GL (Fin s) E) (cτ : Continuous (restrictScalarsRep b τ))
    (θ : E →+* ℂ)
    (real : ∀ (v : closedPoints C) (a : ℕ),
      let F := geometricFrobeniusFamily f y v
      θ (((∏ t, (σ t F).val.charpoly) * (τ F).val.charpoly).coeff a) ∈ Set.range ((↑) : ℝ → ℂ)) :
    ∀ t, ∃ β : ℝ, 0 < β ∧ ∀ (v : closedPoints C) (z : ℂ),
      (((σ t) (geometricFrobeniusFamily f y v)).val.charpoly.map θ).IsRoot z →
      ‖z‖ = β ^ residueDegree f v.val := by
  classical
  intro t
  let B := BigEtaleSite.containing C
  let U := B.obj C (BigEtaleSite.contains_containing _)
  have : FiniteDimensional ℚ_[ℓ] E := Module.Finite.of_basis b
  let j : CompactificationOf (Over.mk f) := Classical.choice IsCofiltered.nonempty
  let p := ringChar k
  have : CharP k p := ringChar.charP k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨n,_,card⟩ := FiniteField.card k p
  obtain ⟨m,ξ,cξ,pol⟩ := remainingBlockRepresentation b r σ ct τ cτ (Finset.univ.erase t)
  apply exists_norm_eq_pow_of_isIotaRealizable_curve B U ℓ f j (Alg k) p n card hp y E b
    (σ t) (ct t) ξ cξ θ
  · intro v a
    let F := geometricFrobeniusFamily f y v
    have eq := Finset.mul_prod_erase (Finset.univ : Finset J) (fun j ↦ (σ j F).val.charpoly) (Finset.mem_univ t)
    change θ (((σ t F).val.charpoly * (ξ F).val.charpoly).coeff a) ∈ _
    rw [pol F,←mul_assoc,eq]
    exact real v a
  · intro L _ _ _
    exact irreducibleAfterScalarExtension_of_oneClosure _ D (irr t) L

end DimensionGrowth
