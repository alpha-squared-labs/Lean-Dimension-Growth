/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffinePhaseTrace
public import Mathlib.RingTheory.Trace.Basic

/-! Compact Frobenius traces for an additive character with values in a
finite extension of the adic coefficient field. The finite Artin–Schreier
monodromy acts on the underlying vector space by field multiplication. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
open scoped Classical MatrixGroups
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {A : Type} [CommRing A] [Algebra k A]
    [ConnectedSpace (Spec (.of A))] (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [Algebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K]
    (P : A) (χ : AddChar k K) (x : GeometricPoint (Spec (.of A)))
local notation "b" => Module.finBasis ℚ_[ℓ] K

def restrictedPhaseRepresentation : EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin (Module.finrank ℚ_[ℓ] K)) ℚ_[ℓ] :=
  (Units.map (Algebra.leftMulMatrix (b)).toMonoidHom).comp (character P χ x (fibreLift (k:=k) P x))

theorem restrictedPhaseRepresentation_continuous : Continuous (restrictedPhaseRepresentation ℓ P χ x) := by
  let : TopologicalSpace Kˣ := ⊥
  let : DiscreteTopology Kˣ := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := Units.map (Algebra.leftMulMatrix (b)).toMonoidHom)).comp
    (character_continuous P χ x _)

variable (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
  [Algebra.FiniteType k A] [IsNoetherianRing A]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
local notation "U" => B.obj (Spec (.of A)) hA
local notation "f" => Spec.algebraMap k A
local notation "ρ" => restrictedPhaseRepresentation ℓ P χ x
local notation "cont" => restrictedPhaseRepresentation_continuous ℓ P χ x
local notation "phase" => LAdicSheaf.representationSheaf B (U) x (ρ) (cont)
local instance : LocallyOfFiniteType (Spec.algebraMap k A) := HasRingHomProperty.Spec_iff.mpr
  (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

omit shV shT in
theorem restrictedPhase_stalkPower (y : closedPoints (Spec (.of A))) (m : ℕ) :
    LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B (U) ℓ (phase) y.val
      (finite_residueField (f) y.val y.property) ^ m) =
      Algebra.trace ℚ_[ℓ] K (affineResidueCharacter χ P y.val ^ m) := by
  rw [trace_rationalStalkFrobenius_representationSheaf_pow B (U) x (f) (ρ) (cont) y m]
  let := finite_residueField (f) y.val y.property
  let c := frobeniusDataOfPath x y (nonempty_finiteEtaleFiberFunctorIso (U).obj (geometricPointAt (U).obj y.val) x).some
  change ((Algebra.leftMulMatrix (b) (character P χ x (fibreLift (k:=k) P x) c.element⁻¹ : K)) ^ m).trace = _
  rw [← map_pow, ← Algebra.trace_eq_matrix_trace, character_closedPointFrobenius P χ x y c]
  rfl

variable (j : CompactificationOf (Over.mk (Spec.algebraMap k A))) (p a : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p ^ a)

/-- Over every finite extension, the trace of the coefficient-field point
sum equals the alternating trace on the actual rational compact cohomology. -/
theorem restrictedPhase_alternatingTrace (aux : ℓ ≠ p) (E : Type) [Field E] [Fintype E] [Algebra k E] :
    Algebra.trace ℚ_[ℓ] K (∑ᶠ t : (A →ₐ[k] E), χ (Algebra.trace k E (t P))) =
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (U) ℓ (f) j (AlgebraicClosure k)
        p a card (phase) i).hom ^ Module.finrank k E) := by
  rw [affineFieldPoint_trace E χ P]
  have tr := arithmeticSchemeExtensionTrace B (U) ℓ (adj:=adj) (shV:=shV) (shT:=shT)
    (f) j (AlgebraicClosure k) p a card (phase) aux (Module.finrank k E) Module.finrank_pos
  simp_rw [restrictedPhase_stalkPower ℓ P χ x B hA] at tr
  rw [← tr]
  let N := Module.finrank k E
  let S := (closedPointsDegreeLE (f) N).filter (fun y ↦ residueDegree (f) y.val ∣ N)
  have support (y : closedPoints (Spec (.of A))) : residueDegree (f) y.val ∣ N ↔ y ∈ S := by
    simp only [S,Finset.mem_filter,closedPointsDegreeLE,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Nat.le_of_dvd Module.finrank_pos h,h⟩,And.right⟩
  rw [finsum_cond_eq_sum_of_cond_iff (t:=S) _ (fun {_} _ ↦ support _),
    finsum_cond_eq_sum_of_cond_iff (t:=S) _ (fun {_} _ ↦ support _), map_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← nsmul_eq_mul, map_nsmul]

end DimensionGrowth.BettiPhaseGraph
