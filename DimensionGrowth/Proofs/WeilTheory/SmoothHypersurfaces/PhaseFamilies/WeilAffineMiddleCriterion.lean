/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffinePhaseTrace
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.FermatPhaseSpectrum
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.SmoothPhaseProduct
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCurveTraceWeights

/-! The geometric middle-degree criteria of Deligne (8.4)–(8.5). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (k : Type) [Field k] [Fintype k]
  (ℓ : ℕ) [Fact ℓ.Prime]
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

variable (ψ : AddChar k ℚ_[ℓ]) (p a : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p ^ a)
  (m : ℕ) (z : GeometricPoint (Spec (.of (MvPolynomial (Fin m) k))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap k (MvPolynomial (Fin m) k))))
local notation "Um" => B.obj (Spec (.of (MvPolynomial (Fin m) k))) (schemeSizeBelow_spec_mvPolynomial k B (Fin m))
local notation "π" => Spec.algebraMap k (MvPolynomial (Fin m) k)
local notation "phase" F:arg => LAdicSheaf.representationSheaf B (Um) z (phaseRepresentation F ψ z)
  (phaseRepresentation_input F ψ z (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "H" F:arg i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (Um) ℓ
  (π) jc (AlgebraicClosure k) (phase F) i
local notation "Fr" F:arg => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (Um) ℓ (π) jc
  (AlgebraicClosure k) p a card (phase F) (m : ℤ)
local instance : LocallyOfFiniteType (Spec.algebraMap k (MvPolynomial (Fin m) k)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem affineSpacePhase_middleFinite (F : MvPolynomial (Fin m) k) (aux : ℓ ≠ p) :
    FiniteDimensional ℚ_[ℓ] (H F (m:ℤ)) ∧ IsIso (Fr F) := by
  have : IsNoetherian (Um).obj := inferInstanceAs (IsNoetherian (Spec (.of (MvPolynomial (Fin m) k))))
  exact ⟨(LAdicSheaf.traceFormula B (Um) ℓ (π) jc (AlgebraicClosure k) p a card aux (phase F)).1 _,
    LAdicSheaf.isIso_rationalGeometricCompactlySupportedFrobenius
      B (Um) ℓ (π) jc (AlgebraicClosure k) p a card (phase F) _⟩

/-- Rank, concentration and weights on the actual group imply the original
bound. Its signed trace is obtained internally from the geometric trace formula. -/
theorem smoothPhaseEstimate_of_geometricMiddle (F : MvPolynomial (Fin m) k) (aux : ℓ ≠ p)
    (ι : ℚ_[ℓ] →+* ℂ) (off : ∀ i : ℤ, i ≠ (m : ℤ) → Subsingleton (H F i))
    (rank : Module.finrank ℚ_[ℓ] (H F (m:ℤ)) ≤ (F.totalDegree-1)^m)
    (weight : letI := (affineSpacePhase_middleFinite B k ℓ ψ p a card m z jc F aux).1
              ∀ w ∈ ((Fr F).hom.charpoly.map ι).roots, ‖w‖ ≤ residueSize k^((m:ℝ)/2)) :
    SmoothPhaseEstimate F (ι.toMonoidHom.compAddChar ψ) := by
  classical
  let := (affineSpacePhase_middleFinite B k ℓ ψ p a card m z jc F aux).1
  have tr := congrArg ι (affineSpacePhase_middleTrace_of_concentrated B k ℓ ψ p a card m F z jc aux off k)
  have phase_eq : phaseSum (ι.toMonoidHom.compAddChar ψ) Set.univ (fun t ↦ MvPolynomial.eval t F) =
      (-1 : ℂ)^m * ι (LinearMap.trace ℚ_[ℓ] _ (Fr F).hom) := by
    simpa [phaseSum, MvPolynomial.aeval_eq_eval, Module.finrank_self] using tr
  have trBound := Deligne.norm_trace_of_root_bound ι (Fr F).hom weight
  unfold SmoothPhaseEstimate
  rw [phase_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine trBound.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact_mod_cast rank

variable (d : ℕ)
local notation "Fermat" => ∑ u : Fin m, (MvPolynomial.X u : MvPolynomial (Fin m) k) ^ (d+1)

/-- On the actual Fermat fibre concentration alone forces both rank
and weight, by comparison of all positive power traces. -/
theorem fermatSpace_middleRankWeight_of_concentrated (aux : ℓ ≠ p) (nt : ψ ≠ 1)
    (tame : ((d+1 : ℕ) : k) ≠ 0) (ι : ℚ_[ℓ] →+* ℂ)
    (off : ∀ i : ℤ, i ≠ (m : ℤ) → Subsingleton (H (Fermat) i)) :
    letI := (affineSpacePhase_middleFinite B k ℓ ψ p a card m z jc (Fermat) aux).1
    Module.finrank ℚ_[ℓ] (H (Fermat) (m:ℤ)) = d^m ∧
      ∀ w : (((Fr (Fermat)).hom.charpoly).map ι).roots, ‖(w:ℂ)‖ = (Real.sqrt (Fintype.card k))^m := by
  classical
  obtain ⟨fd, iso⟩ := affineSpacePhase_middleFinite B k ℓ ψ p a card m z jc (Fermat) aux
  let σ := (asIso (Fr (Fermat))).toLinearEquiv
  let θ := ι.toMonoidHom.compAddChar ψ
  have nt' : θ ≠ 1 := by
    intro eq
    apply nt
    ext t
    exact ι.injective ((DFunLike.congr_fun eq t).trans (map_one ι).symm)
  apply fermatMiddle_rank_weight θ m nt' tame ι σ
  intro E _ _ _
  have h := affineSpacePhase_middleTrace_of_concentrated B k ℓ ψ p a card m (Fermat) z jc aux off E
  have eq : LinearMap.trace ℚ_[ℓ] _ ((Fr (Fermat)).hom ^ Module.finrank k E) =
      (-1:ℚ_[ℓ])^m * ∑ t : Fin m → E, ψ (Algebra.trace k E (MvPolynomial.aeval t (Fermat))) := by
    rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  change ι (LinearMap.trace ℚ_[ℓ] _ ((Fr (Fermat)).hom ^ Module.finrank k E)) =
    (-1:ℂ)^m * ∑ t : Vec E m, ι (ψ (Algebra.trace k E (∑ u, t u ^ (d+1))))
  simpa only [map_mul,map_pow,map_neg,map_one,map_sum,MvPolynomial.aeval_X] using congrArg ι eq

end DimensionGrowth
