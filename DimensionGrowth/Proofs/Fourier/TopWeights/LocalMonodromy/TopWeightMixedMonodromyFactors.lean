/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyCurvePropagation

/-! Integral pure weights of the global continuous factors of an
arithmetic lisse representation from its mixedness, real companion
and connected-cover curves. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
local notation "Fr" v:arg => geometricFrobeniusFamily f x (v)

/-- On a smooth affine parameter variety with the connected-cover curve
property, a single mixed realizable rational representation factors into
continuous pure blocks. The same finite extension and blocks work at
every extension of the chosen complex embedding. -/
theorem mixedRepresentation_pureBlocks_of_testCurves {ℓ : ℕ} [Fact ℓ.Prime] (hp : ℓ ≠ ringChar k)
    {r : ℕ} (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[ℓ]) (hr : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) (mixed : IsPointwiseMixedOfWeightLE f x (Fintype.card k) ι w ρ)
    (realizable : IsIotaRealizable f x ι ρ) (s : closedPoints X) (one : residueDegree f s.val = 1)
    (curves : ∀ Y : FiniteEtaleOver X, ConnectedSpace Y.left → HasConnectedMonodromyTestCurves f s Y) :
    ∃ (E : IntermediateField ℚ_[ℓ] ℂ_[ℓ]) (d : ℕ) (b : Module.Basis (Fin d) ℚ_[ℓ] E)
      (J : Finset ℤ) (rank : J → ℕ) (σ : (t : J) → EtaleFundamentalGroup X x →* GL (Fin (rank t)) E),
      (∀ t, 0 < rank t ∧ Continuous (restrictScalarsRep b (σ t))) ∧
      (∀ g, (ρ g).val.charpoly.map (algebraMap ℚ_[ℓ] E) = ∏ t, (σ t g).val.charpoly) ∧
      ∀ t (θ : E →+* ℂ), (∀ a, θ (algebraMap ℚ_[ℓ] E a) = ι a) → ∃ u : ℤ, u ≤ w ∧
        ∀ v z, ((σ t (Fr v)).val.charpoly.map θ).IsRoot z →
          ‖z‖ = (((Fintype.card k : ℝ) ^ ((u : ℝ) / 2)) ^ residueDegree f v.val) := by
  classical
  let b₀ := Module.finBasis ℚ_[ℓ] ℚ_[ℓ]
  have hρ : Continuous (restrictScalarsRep b₀ ρ) := by
    apply continuous_restrictScalarsRep
    have h := continuous_restrictScalarsMatrix_map b₀ (Units.continuous_val.comp hr)
    have eq (g : EtaleFundamentalGroup X x) : (ρ g).val.map (algebraMap ℚ_[ℓ] ℚ_[ℓ]) = (ρ g).val := rfl
    simpa only [Function.comp_apply,eq] using h
  let B := BigEtaleSite.containing X
  let U := B.obj X (BigEtaleSite.contains_containing _)
  obtain ⟨E,d,b,J,rank,σ,blocks,pol⟩ := coefficientRepresentation_irreducibleBlocks B U x b₀ ℂ_[ℓ] ρ hρ
  obtain ⟨r',ρ',ct',real⟩ := realizable
  let τ := (GeneralLinearGroup.map (algebraMap ℚ_[ℓ] E)).comp ρ'
  have cτ : Continuous (restrictScalarsRep b τ) :=
    continuous_restrictScalarsRep b _ (continuous_restrictScalarsMatrix_map b (Units.continuous_val.comp ct'))
  refine ⟨E,d,b,J,rank,σ,fun t ↦ ⟨(blocks t).1,(blocks t).2.1⟩,pol,fun t θ hθ ↦ ?_⟩
  have realθ (v : closedPoints X) (j : ℕ) : θ (((∏ t, (σ t (Fr v)).val.charpoly) * (τ (Fr v)).val.charpoly).coeff j) ∈
      Set.range ((↑) : ℝ → ℂ) := by
    rw [←pol,show (τ (Fr v)).val.charpoly = (ρ' (Fr v)).val.charpoly.map (algebraMap ℚ_[ℓ] E) from Matrix.charpoly_map _ _,
      ←Polynomial.map_mul,Polynomial.coeff_map,hθ]
    exact real v j
  obtain ⟨β,pos,pure⟩ := irreducibleCoefficientBlocks_globalRadii f x hp b rank σ
    (fun t ↦ (blocks t).2.1) (fun t ↦ (blocks t).1) (fun t ↦ (blocks t).2.2) τ cτ θ realθ s one curves t
  have divides (v : closedPoints X) : (σ t (Fr v)).val.charpoly ∣ (ρ (Fr v)).val.charpoly.map (algebraMap ℚ_[ℓ] E) := by
    rw [pol]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  obtain ⟨u,hu,h⟩ := exists_int_weight_of_norm_eq_pow ι θ hθ (fun v : closedPoints X ↦ residueDegree f v.val)
    (fun v ↦ residueDegree_pos f v.val v.property) (Fintype.one_lt_card (α:=k)) _ _ divides mixed pos pure
  refine ⟨u,hu,fun v z hz ↦ ?_⟩
  rw [h v z hz,←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

end DimensionGrowth
