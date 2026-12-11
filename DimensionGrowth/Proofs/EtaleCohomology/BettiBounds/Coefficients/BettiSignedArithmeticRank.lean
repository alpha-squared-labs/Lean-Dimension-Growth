/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationCommutantCohomology

/-! Field multiplication commutes with both scalar factors of the signed monodromy. Its
integral part therefore acts on the rational compact groups, and inverting
the auxiliary prime recovers the full coefficient field on each group. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [ConnectedSpace (Spec (.of A))]
  (ℓ : ℕ) [Fact ℓ.Prime] [Field K] [Algebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K]
  (P u : A) (hu : IsUnit u) (two : IsUnit (2:A)) (χ : AddChar k K) (x : GeometricPoint (Spec (.of A)))
local notation "α" => Algebra.leftMulMatrix (Module.finBasis ℚ_[ℓ] K)
local notation "ρ" => signedPhaseRepresentation ℓ P u hu two χ x
local notation "cont" => signedPhaseRepresentation_continuous ℓ P u hu two χ x

theorem signedPhase_scalarCommutes (e : K) (g : EtaleFundamentalGroup (Spec (.of A)) x) :
    (α) e * ((ρ) g).val = ((ρ) g).val * (α) e := by
  change (α) e * (α) _ = (α) _ * (α) e
  rw [← map_mul, mul_comm e, map_mul]

variable (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) [IsNoetherianRing A]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
local notation "U" => B.obj (Spec (.of A)) hA
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "G" => representationSheafCommutantCoefficientSheaf B (U) x (ρ) (cont) (α)
  (signedPhase_scalarCommutes ℓ P u hu two χ x)
local notation "π" => Spec.algebraMap k A
variable (j : CompactificationOf (Over.mk (Spec.algebraMap k A)))
local notation "H" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) ℓ (π) j
  (AlgebraicClosure k) (LAdicSheaf.representationSheaf B (U) x (ρ) (cont)) i

def signedPhase_coefficientRank (i : ℤ) : ℕ :=
  letI : Module K (H i) := (G).rationalCohomologyModule (π) j (AlgebraicClosure k) i K
  Module.finrank K (H i)

theorem signedPhase_finrank (i : ℤ) :
    Module.finrank ℚ_[ℓ] (H i) = Module.finrank ℚ_[ℓ] K * signedPhase_coefficientRank ℓ P u hu two χ x B hA j i := by
  let : Module K (H i) := (G).rationalCohomologyModule (π) j (AlgebraicClosure k) i K
  let : IsScalarTower ℚ_[ℓ] K (H i) := (G).rationalCohomologyModule_isScalarTower (π) j (AlgebraicClosure k) i K (fun _ ↦ rfl)
  exact (Module.finrank_mul_finrank ℚ_[ℓ] K (H i)).symm

end DimensionGrowth.BettiPhaseGraph
