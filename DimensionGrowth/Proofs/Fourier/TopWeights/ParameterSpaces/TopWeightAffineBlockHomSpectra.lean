/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedBlockPowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightAllAffineTateClass

/-! On an affine smooth stratum, each pair of selected coefficient blocks
has power sums of the required weights. For the diagonal pairs the actual
compact End groups supply the top Tate root. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
    {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (a : ℕ) [SmoothOfRelativeDimension a f]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
    (A : Type) [CommRing A] [Algebra k A] (eA : U.obj ≅ Spec (.of A)) (overBase : eA.hom ≫ Spec.algebraMap k A = f)
    [ConnectedSpace ↥(pullback (Spec.algebraMap k A) (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
    (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {l : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E)
    {I : Type} (r : I → ℕ) (ρ : (t : I) → EtaleFundamentalGroup U.obj x →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep b (ρ t))) (pos : ∀ t, 0 < r t)
    (θ : E →+* ℂ) (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)
local notation "T" v:arg w:arg => kroneckerRepresentation (contragredient (ρ v)) (ρ w)
local notation "hT" v:arg w:arg => continuous_restrictScalarsRep_kroneckerRepresentation b
  (continuous_restrictScalarsRep_contragredient b (ct v)) (ct w)

include eA overBase j card hp ct pos one in
/-- The blocks can have different weights at every other embedding. At
the chosen embedding a common marked radius selects all ordered pairs. -/
theorem affineBlockHom_weightedSpectra
    (pure : ∀ t (e : E →+* ℂ), (∀ c, e (algebraMap ℚ_[2] E c) = θ (algebraMap ℚ_[2] E c)) →
      ∃ R : ℝ, 0 < R ∧ ∀ y z, (((ρ t) (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = R^residueDegree f y.val)
    (same : ∃ R : ℝ, 0 < R ∧ ∀ t z, (((ρ t) (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = R) :
    ∃ P : I × I → ℕ → Multiset ℂ,
      (∀ t i z, z ∈ P t i → ∃ w : ℤ, w ≤ i ∧ ‖z‖ = (Fintype.card k:ℝ)^((w:ℝ)/2)) ∧
      (∀ t, (Fintype.card k : ℂ)^a ∈ P (t,t) (2*a)) ∧
      ∀ (t : I × I) (L : Type) [Field L] [Finite L] [Algebra k L] (N : ℕ), 0 < N → Module.finrank k L = N →
        ∑ᶠ v : fieldValuedPoints f L, (let y := topWeightClosedPointOfFieldPoint f L v
          θ ((((T t.1 t.2) (Fr y)).val ^ (N / residueDegree f y.val)).trace)) = Deligne.alternatingRootPowers a N (P t) := by
  classical
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  have : Nonempty U.obj := ConnectedSpace.toNonempty
  have dim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field a f).le
  have pair (t : I × I) : ∃ P : ℕ → Multiset ℂ,
      (∀ i z, z ∈ P i → ∃ w : ℤ, w ≤ i ∧ ‖z‖ = (Fintype.card k:ℝ)^((w:ℝ)/2)) ∧
      (t.1 = t.2 → (Fintype.card k : ℂ)^a ∈ P (2*a)) ∧
      ∀ (L : Type) [Field L] [Finite L] [Algebra k L] (N : ℕ), 0 < N → Module.finrank k L = N →
        ∑ᶠ v : fieldValuedPoints f L, (let y := topWeightClosedPointOfFieldPoint f L v
          θ ((((T t.1 t.2) (Fr y)).val ^ (N / residueDegree f y.val)).trace)) = Deligne.alternatingRootPowers a N P := by
    obtain ⟨u,v⟩ := t
    by_cases eq : u = v
    · subst v
      let P (i : ℕ) := (coefficientCompactPolynomial B U f j p n card hp x E b (T u u) (hT u u) θ (i:ℤ)).roots
      refine ⟨P,?_,fun _ ↦ affineParameter_endTateRoot_allDimensions A B U f a eA overBase j p n card hp x
        E b (ρ u) (ct u) (pos u) θ,fun L _ _ _ N hN hL ↦
          coefficient_fieldPointTracePowers B U f j p n card hp x E b (T u u) (hT u u) θ a dim L N hN hL⟩
      intro i z hz
      apply coefficientCompact_rootWeight_of_unitSpectrum B U f j p n card hp x E b (T u u) (hT u u)
        (θ.comp (algebraMap ℚ_[2] E)) θ (fun _ ↦ rfl) _ i z (Polynomial.isRoot_of_mem_roots hz)
      intro e he y α hα
      obtain ⟨R,hR,h⟩ := pure u e he
      exact matrixEndomorphism_root_norm (ρ u) e (Fr y) (pow_pos hR _) (h y) hα
    · obtain ⟨P,wts,traces⟩ := markedBlock_weightedPowerSpectrum B U f j p n card hp x E b (T u v) (hT u v) θ s one
          a dim (Nat.mul_pos (pos u) (pos v)) (by
            intro e he
            obtain ⟨R,hR,hu⟩ := pure u e he
            obtain ⟨S,hS,hv⟩ := pure v e he
            refine ⟨S/R,div_pos hS hR,fun y z hz ↦ ?_⟩
            rw [div_pow]
            exact matrixHom_root_norm e (ρ u) (ρ v) (Fr y) (pow_pos hR _) (pow_pos hS _) (hu y) (hv y) hz) (by
            obtain ⟨R,hR,h⟩ := same
            intro z hz
            simpa only [div_self hR.ne'] using matrixHom_root_norm θ (ρ u) (ρ v) (Fr s) hR hR (h u) (h v) hz)
      exact ⟨P,wts,fun h ↦ (eq h).elim,traces⟩
  choose P bounds top powers using pair
  exact ⟨P,bounds,fun t ↦ top (t,t) rfl,powers⟩

end DimensionGrowth
