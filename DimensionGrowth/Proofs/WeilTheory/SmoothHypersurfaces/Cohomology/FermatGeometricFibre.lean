/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffineMiddleCriterion
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatAdicConcentration

/-! Rank, weight and all extension traces on the actual high-dimensional
Fermat fibre of Deligne (8.10), and specialization to an original fibre. -/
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

variable (d : ℕ)
local notation "Fermat" => ∑ u : Fin m, (MvPolynomial.X u : MvPolynomial (Fin m) k) ^ (d+1)


/-- The actual middle group of the Fermat fibre has the full Gauss spectrum
in absolute value. Its concentration has been proved in all dimensions. -/
theorem fermatSpace_middleRankWeight (aux : ℓ ≠ p) (nt : ψ ≠ 1)
    (tame : ((d+1 : ℕ) : k) ≠ 0) (ι : ℚ_[ℓ] →+* ℂ) :
    letI := (affineSpacePhase_middleFinite B k ℓ ψ p a card m z jc (Fermat) aux).1
    Module.finrank ℚ_[ℓ] (H (Fermat) (m:ℤ)) = d^m ∧
      ∀ w : (((Fr (Fermat)).hom.charpoly).map ι).roots, ‖(w:ℂ)‖ = (Real.sqrt (Fintype.card k))^m := by
  apply fermatSpace_middleRankWeight_of_concentrated B k ℓ ψ p a card m z jc d aux nt tame ι
  exact PhasePair.fermatPhase_rationalMiddle B k ℓ ψ m z jc (d+1) (by omega)
    (fun h ↦ tame ((CharP.cast_eq_zero_iff k p _).2 ((ringChar.eq k p) ▸ h))) nt ((ringChar.eq k p).symm ▸ aux)

/-- Every extension-field sum is the signed trace on the genuine Fermat
middle group, including the zero-variable case. -/
theorem fermatSpace_middleTrace (aux : ℓ ≠ p) (nt : ψ ≠ 1) (tame : ((d+1 : ℕ) : k) ≠ 0)
    (E : Type) [Field E] [Fintype E] [Algebra k E] :
    (∑ t : Fin m → E, ψ (Algebra.trace k E (∑ u, (t u)^(d+1)))) =
      (-1 : ℚ_[ℓ])^m * LinearMap.trace ℚ_[ℓ] _ ((Fr (Fermat)).hom ^ Module.finrank k E) := by
  have off := PhasePair.fermatPhase_rationalMiddle B k ℓ ψ m z jc (d+1) (by omega)
    (fun h ↦ tame ((CharP.cast_eq_zero_iff k p _).2 ((ringChar.eq k p) ▸ h))) nt ((ringChar.eq k p).symm ▸ aux)
  simpa only [map_sum, map_pow, MvPolynomial.aeval_X] using
    affineSpacePhase_middleTrace_of_concentrated B k ℓ ψ p a card m (Fermat) z jc aux off E

/-- On the deformation family, a comparison of the geometric cohomology
spaces in each degree and an upper weight bound on the original fibre
suffice. No Frobenius equivariance of the fibre comparisons is assumed. -/
theorem smoothPhaseEstimate_of_fermatGeometricComparison (F : MvPolynomial (Fin m) k)
    (deg : F.totalDegree = d+1) (aux : ℓ ≠ p) (nt : ψ ≠ 1) (tame : ((d+1 : ℕ) : k) ≠ 0)
    (ι : ℚ_[ℓ] →+* ℂ) (same : ∀ q : ℤ, Nonempty ((H F q) ≃ₗ[ℚ_[ℓ]] (H (Fermat) q)))
    (weight : letI := (affineSpacePhase_middleFinite B k ℓ ψ p a card m z jc F aux).1
              ∀ w ∈ ((Fr F).hom.charpoly.map ι).roots, ‖w‖ ≤ residueSize k^((m:ℝ)/2)) :
    SmoothPhaseEstimate F (ι.toMonoidHom.compAddChar ψ) := by
  apply smoothPhaseEstimate_of_geometricMiddle B k ℓ ψ p a card m z jc F aux ι _ _ weight
  · intro q off
    have := PhasePair.fermatPhase_rationalMiddle B k ℓ ψ m z jc (d+1) (by omega)
      (fun h ↦ tame ((CharP.cast_eq_zero_iff k p _).2 ((ringChar.eq k p) ▸ h))) nt ((ringChar.eq k p).symm ▸ aux) q off
    exact (same q).some.injective.subsingleton
  · rw [(same m).some.finrank_eq, (fermatSpace_middleRankWeight B k ℓ ψ p a card m z jc d aux nt tame ι).1, deg]
    simp

end DimensionGrowth
