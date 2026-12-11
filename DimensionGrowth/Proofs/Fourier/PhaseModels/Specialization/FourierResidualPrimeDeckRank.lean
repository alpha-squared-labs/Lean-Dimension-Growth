/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckEigenspaceReduction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeDeckEigenspaces

/-! Reduction of prime-order multiplicities from the characteristic-zero
deck trace to the original finite coefficient eigenspaces. -/
public noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier

variable {R G V : Type*} [CommRing R] [IsLocalRing R] [Group G] [Fintype G]
    [Invertible (Fintype.card G : R)] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    {p : ℕ} [hp : Fact p.Prime] (ρ : Representation R G V) (χ : G →* Rˣ)
    (g : G) (gen : ∀ h : G, ∃ n : ℕ, g ^ n = h) (order : g^p = 1)
    (K k : Type*) [Field K] [CharZero K] [IsAlgClosed K] [Field k] [Algebra R K] [Algebra R k]
    (prim : IsPrimitiveRoot (algebraMap R K (χ g).val) p)
local notation "T" F:arg => (extendLattice F ρ g : Module.End F (F ⊗[R] V))
include gen order prim in
/-- Each nontrivial eigencharacter in the residue field has the common
multiplicity determined by the full rank and the invariant rank. The
rational trace is needed only in characteristic zero. -/
theorem residualPrimeDeckEigenspaceRank (t : ℚ) (trace : LinearMap.trace K _ (T K) = t)
    (j : Fin p) (nontrivial : j ≠ 0) :
    finrank k (k ⊗[R] V) = finrank k (Module.End.eigenspace (T k) 1) +
      (p-1) * finrank k (Module.End.eigenspace (T k) ((algebraMap R k (χ g).val)^j.val)) := by
  have periodic : (T K)^p = 1 := by rw [←map_pow,order,map_one]
  have h := primeDeckEigenspaceRank prim (T K) periodic t trace j nontrivial
  have fixed := deckEigenspaceRank_specialization ρ (1 : G →* Rˣ) g gen K k
  have eig := deckEigenspaceRank_specialization ρ (χ ^ j.val) g gen K k
  -- Each dimension is a dependent type of its eigenvalue. Rewriting the
  -- scalar as an argument to D transports all of its instances together.
  let DK (x : K) := finrank K (Module.End.eigenspace (extendLattice K ρ g) x)
  let Dk (x : k) := finrank k (Module.End.eigenspace (extendLattice k ρ g) x)
  change DK (algebraMap R K ((1 : G →* Rˣ) g).val) =
    Dk (algebraMap R k ((1 : G →* Rˣ) g).val) at fixed
  change DK (algebraMap R K ((χ ^ j.val) g).val) =
    Dk (algebraMap R k ((χ ^ j.val) g).val) at eig
  simp only [MonoidHom.one_apply,Units.val_one,map_one] at fixed
  simp only [MonoidHom.pow_apply,Units.val_pow_eq_pow_val,map_pow] at eig
  change finrank K (K ⊗[R] V) = DK 1 + (p-1) * DK ((algebraMap R K (χ g).val)^j.val) at h
  change finrank k (k ⊗[R] V) = Dk 1 + (p-1) * Dk ((algebraMap R k (χ g).val)^j.val)
  rw [Module.finrank_baseChange,fixed,eig] at h
  rwa [Module.finrank_baseChange]

end DimensionGrowth.Fourier
