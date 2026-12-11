/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticMonodromy
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticPoints

/-! The lisse sheaf on the principal open combines the Artin–Schreier
line with the sign of the square-root fibre. Its geometric compact
cohomology has the quadratic weighted point sums as its alternating traces. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
open scoped Classical MatrixGroups
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {A : Type} [CommRing A] [Nontrivial A] [Algebra k A]
    [ConnectedSpace (Spec (.of A))] (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [Algebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K]
    (P u : A) (hu : IsUnit u) (two : IsUnit (2:A)) (χ : AddChar k K) (x : GeometricPoint (Spec (.of A)))
local notation "b" => Module.finBasis ℚ_[ℓ] K

def signedPhaseCharacter : EtaleFundamentalGroup (Spec (.of A)) x →* Kˣ :=
  character P χ x (fibreLift (k:=k) P x) *
    (Units.map (Int.castRingHom K).toMonoidHom).comp (squareRootSign u hu two x)

def signedPhaseRepresentation : EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin (Module.finrank ℚ_[ℓ] K)) ℚ_[ℓ] :=
  (Units.map (Algebra.leftMulMatrix (b)).toMonoidHom).comp (signedPhaseCharacter P u hu two χ x)

theorem signedPhaseRepresentation_continuous : Continuous (signedPhaseRepresentation ℓ P u hu two χ x) := by
  let : TopologicalSpace Kˣ := ⊥
  let : DiscreteTopology Kˣ := ⟨rfl⟩
  have sign := etalePermutationSign_continuous x (squareRootEtaleCover u hu two)
    (fun s ↦ Units.map (Int.castRingHom K).toMonoidHom s)
  have add := character_continuous P χ x (fibreLift (k:=k) P x)
  exact (continuous_of_discreteTopology (f := Units.map (Algebra.leftMulMatrix (b)).toMonoidHom)).comp (add.mul sign)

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
local notation "ρ" => signedPhaseRepresentation ℓ P u hu two χ x
local notation "cont" => signedPhaseRepresentation_continuous ℓ P u hu two χ x
local notation "phase" => LAdicSheaf.representationSheaf B (U) x (ρ) (cont)
local instance : LocallyOfFiniteType (Spec.algebraMap k A) := HasRingHomProperty.Spec_iff.mpr
  (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

omit shV shT in
theorem signedPhase_stalkPower (y : closedPoints (Spec (.of A))) (m : ℕ) :
    LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B (U) ℓ (phase) y.val
      (finite_residueField (f) y.val y.property) ^ m) =
      Algebra.trace ℚ_[ℓ] K (signedResidueCharacter χ P u y.val ^ m) := by
  rw [trace_rationalStalkFrobenius_representationSheaf_pow B (U) x (f) (ρ) (cont) y m]
  let := finite_residueField (f) y.val y.property
  let c := frobeniusDataOfPath x y (nonempty_finiteEtaleFiberFunctorIso (U).obj (geometricPointAt (U).obj y.val) x).some
  change ((Algebra.leftMulMatrix (b) (signedPhaseCharacter P u hu two χ x c.element⁻¹ : K)) ^ m).trace = _
  rw [← map_pow, ← Algebra.trace_eq_matrix_trace]
  congr 2
  change (character P χ x (fibreLift (k:=k) P x) c.element⁻¹ : K) * ((squareRootSign u hu two x c.element⁻¹ : ℤ) : K) = _
  rw [character_closedPointFrobenius P χ x y c, squareRootSign_closedPoint u hu two x y c]
  simp only [signedResidueCharacter,dite_eq_left (finite_residueField (f) y.val y.property)]
  rfl

variable (j : CompactificationOf (Over.mk (Spec.algebraMap k A))) (p a : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p ^ a)

/-- Over every finite extension, the trace of the coefficient-field point
sum equals the alternating trace on the actual rational compact cohomology. -/
theorem signedPhase_alternatingTrace (aux : ℓ ≠ p) (odd : ringChar k ≠ 2) (E : Type) [Field E] [Fintype E] [Algebra k E] :
    Algebra.trace ℚ_[ℓ] K (∑ᶠ t : (A →ₐ[k] E), (χ (Algebra.trace k E (t P)) * (quadraticChar E (t u) : K))) =
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (U) ℓ (f) j (AlgebraicClosure k)
        p a card (phase) i).hom ^ Module.finrank k E) := by
  rw [signedFieldPoint_trace E χ P u odd]
  have tr := arithmeticSchemeExtensionTrace B (U) ℓ (adj:=adj) (shV:=shV) (shT:=shT)
    (f) j (AlgebraicClosure k) p a card (phase) aux (Module.finrank k E) Module.finrank_pos
  simp_rw [signedPhase_stalkPower ℓ P u hu two χ x B hA] at tr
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
