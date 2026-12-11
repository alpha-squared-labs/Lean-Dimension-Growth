/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedBlockNormalization
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientTracePowers

/-! Removing the marked twist from the alternating compact traces.
Every scalar factor has complex norm one in the chosen embedding, so the
degree-wise weight bounds suffice for the normalized `Claim.detectTopWeight` moment. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- Multiplying every compact root by a fixed phase multiplies its entire
alternating power sum by the same power of that phase. -/
theorem alternatingRootPowers_mulPhase (a N : ℕ) (S : ℕ → Multiset ℂ) (u : ℂ) :
    Deligne.alternatingRootPowers a N (fun i ↦ (S i).map (u * ·)) = u^N * Deligne.alternatingRootPowers a N S := by
  unfold Deligne.alternatingRootPowers
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (t : Multiset ℂ) : ((t.map (u * ·)).map (·^N)).sum = u^N * (t.map (·^N)).sum := by
    induction t using Multiset.induction with
    | empty => simp
    | cons x t ih => simp only [Multiset.map_cons,Multiset.sum_cons,mul_pow,ih,mul_add]
  rw [h,mul_left_comm]

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
    {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
    (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b ρ))
    (θ : E →+* ℂ) (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
    (a : ℕ) (dim : topologicalKrullDim U.obj ≤ a)
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

include j card hp ct one dim in
/-- A block pure at every embedding and of weight zero at the chosen one
has a single alternating power-sum expansion with degree-wise weight bounds,
even when the weights at the other embeddings differ. -/
theorem markedBlock_weightedPowerSpectrum (rank : 0 < r)
    (pure : ∀ e : E →+* ℂ, (∀ c, e (algebraMap ℚ_[2] E c) = θ (algebraMap ℚ_[2] E c)) →
      ∃ R : ℝ, 0 < R ∧ ∀ y z, ((ρ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = R^residueDegree f y.val)
    (unit : ∀ z, ((ρ (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = 1) :
    ∃ P : ℕ → Multiset ℂ,
      (∀ i z, z ∈ P i → ∃ w : ℤ, w ≤ i ∧ ‖z‖ = (Fintype.card k:ℝ)^((w:ℝ)/2)) ∧
      ∀ (L : Type) [Field L] [Finite L] [Algebra k L] (N : ℕ), 0 < N → Module.finrank k L = N →
        ∑ᶠ v : fieldValuedPoints f L, (let y := topWeightClosedPointOfFieldPoint f L v
          θ (((ρ (Fr y)).val ^ (N / residueDegree f y.val)).trace)) = Deligne.alternatingRootPowers a N P := by
  classical
  obtain ⟨E',_,_,l,b',σ,e,u,cont,abs,units,traces⟩ :=
    exists_markedBlockNormalization B U f x p n card E b ρ ct θ s one rank pure unit
  have : FiniteDimensional ℚ_[2] E' := Module.Finite.of_basis b'
  let Z (i : ℕ) := (coefficientCompactPolynomial B U f j p n card hp x E' b' σ cont e i).roots
  refine ⟨fun i ↦ (Z i).map (u * ·),?_,?_⟩
  · intro i z hz
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_mul,abs,one_mul]
    exact coefficientCompact_rootWeight_of_unitSpectrum B U f j p n card hp x E' b' σ cont
      (e.comp (algebraMap ℚ_[2] E')) e (fun _ ↦ rfl) units i t (Polynomial.isRoot_of_mem_roots ht)
  · intro L _ _ _ N pos degree
    rw [alternatingRootPowers_mulPhase,←coefficient_fieldPointTracePowers B U f j p n card hp x E'
      b' σ cont e a dim L N pos degree,mul_finsum]
    apply finsum_congr
    intro v
    let y := topWeightClosedPointOfFieldPoint f L v
    have dv : residueDegree f y.val ∣ N := degree ▸
      (isClosed_and_dvd_of_residueEmbeddings f L (fieldValuedPointsEquiv f L v).1 (fieldValuedPointsEquiv f L v).2).2
    simpa only [Nat.mul_div_cancel' dv] using traces y (N / residueDegree f y.val)

end DimensionGrowth
