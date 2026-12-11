/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffinePointTrace
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilArithmeticPowerTrace
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierStacksFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel

/-! The actual compact Frobenius alternating trace for a polynomial
phase on any connected affine scheme of finite type over a finite field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Polynomial
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (k : Type) [Field k] [Fintype k]
  {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsNoetherianRing A]
  [ConnectedSpace (Spec (.of A))]
  (hA : B.Contains (Spec (.of A))) (x : GeometricPoint (Spec (.of A))) (ℓ : ℕ) [Fact ℓ.Prime]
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

variable (P : A) (ψ : AddChar k ℚ_[ℓ])
local notation "U" => B.obj (Spec (.of A)) hA
local notation "f" => Spec.algebraMap k A
local notation "ρ" => phaseRepresentation P ψ x
local notation "cont" => (phaseRepresentation_input P ψ x (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "sheaf" => LAdicSheaf.representationSheaf B (U) x (ρ) (cont)
local instance : LocallyOfFiniteType (Spec.algebraMap k A) := HasRingHomProperty.Spec_iff.mpr
  (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

omit shV shT in
theorem affinePhase_stalkPower (y : closedPoints (Spec (.of A))) (m : ℕ) :
    LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B (U) ℓ (sheaf) y.val
      (finite_residueField (f) y.val y.property) ^ m) = affineResidueCharacter ψ P y.val ^ m := by
  rw [trace_rationalStalkFrobenius_representationSheaf_pow B (U) x (f) (ρ) (cont) y m]
  let := finite_residueField (f) y.val y.property
  let c := frobeniusDataOfPath x y (nonempty_finiteEtaleFiberFunctorIso (U).obj (geometricPointAt (U).obj y.val) x).some
  change ((Matrix.scalar (Fin 1) (character P ψ x (fibreLift (k := k) P x) c.element⁻¹ : ℚ_[ℓ])) ^ m).trace = _
  rw [← map_pow,Matrix.trace_fin_one,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
  exact congrArg (· ^ m) (character_closedPointFrobenius P ψ x y c)

variable (j : CompactificationOf (Over.mk (Spec.algebraMap k A))) (p a : ℕ) [Fact p.Prime] [CharP k p]
  (card : Fintype.card k = p ^ a)

theorem affinePhase_alternatingTrace (aux : ℓ ≠ p) (E : Type) [Field E] [Fintype E] [Algebra k E] :
    (∑ᶠ t : (A →ₐ[k] E), ψ (Algebra.trace k E (t P))) =
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (U) ℓ (f) j (AlgebraicClosure k)
        p a card (sheaf) i).hom ^ Module.finrank k E) := by
  rw [affineFieldPoint_trace E ψ P]
  have tr := arithmeticSchemeExtensionTrace B (U) ℓ (adj := adj) (shV := shV) (shT := shT)
    (f) j (AlgebraicClosure k) p a card (sheaf) aux (Module.finrank k E) Module.finrank_pos
  simp_rw [affinePhase_stalkPower B k hA x ℓ P ψ] at tr
  exact tr

/-- Evaluation is the full collection of field-valued tuples on affine space. -/
def affineCoordinateEvaluation (k E : Type) [Field k] [Field E] [Algebra k E] (m : ℕ) :
    (Fin m → E) ≃ (MvPolynomial (Fin m) k →ₐ[k] E) where
  toFun := MvPolynomial.aeval
  invFun φ i := φ (MvPolynomial.X i)
  left_inv t := funext (fun i ↦ MvPolynomial.aeval_X t i)
  right_inv φ := MvPolynomial.algHom_ext (fun i ↦ MvPolynomial.aeval_X (fun j ↦ φ (MvPolynomial.X j)) i)

variable (m : ℕ) (F : MvPolynomial (Fin m) k)
  (z : GeometricPoint (Spec (.of (MvPolynomial (Fin m) k))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap k (MvPolynomial (Fin m) k))))
local notation "Um" => B.obj (Spec (.of (MvPolynomial (Fin m) k))) (schemeSizeBelow_spec_mvPolynomial k B (Fin m))
local notation "phaseF" => LAdicSheaf.representationSheaf B (Um) z (phaseRepresentation F ψ z)
  (phaseRepresentation_input F ψ z (fun _ : Unit ↦ 1) (ringChar k)).1

/-- Deligne (8.4.2), including all extension-field powers and arbitrary
polynomials, with no smoothness or concentration hypothesis. -/
theorem affineSpacePhase_alternatingTrace (aux : ℓ ≠ p) (E : Type) [Field E] [Fintype E] [Algebra k E] :
    (∑ t : Fin m → E, ψ (Algebra.trace k E (MvPolynomial.aeval t F))) =
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (Um) ℓ
        (Spec.algebraMap k (MvPolynomial (Fin m) k)) jc (AlgebraicClosure k) p a card (phaseF) i).hom ^ Module.finrank k E) := by
  have h := affinePhase_alternatingTrace B k (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) z ℓ F ψ jc p a card aux E
  rw [← finsum_comp_equiv (affineCoordinateEvaluation k E m), finsum_eq_sum_of_fintype] at h
  exact h

/-- When compact cohomology is concentrated in the middle, its power trace
already supplies the signed phase formula of the deformation criterion. -/
theorem affineSpacePhase_middleTrace_of_concentrated (aux : ℓ ≠ p)
    (off : ∀ i : ℤ, i ≠ (m : ℤ) → Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B (Um) ℓ (Spec.algebraMap k (MvPolynomial (Fin m) k)) jc (AlgebraicClosure k) (phaseF) i))
    (E : Type) [Field E] [Fintype E] [Algebra k E] :
    (∑ t : Fin m → E, ψ (Algebra.trace k E (MvPolynomial.aeval t F))) =
      (-1 : ℚ_[ℓ])^m * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B (Um) ℓ
        (Spec.algebraMap k (MvPolynomial (Fin m) k)) jc (AlgebraicClosure k) p a card (phaseF) m).hom ^ Module.finrank k E) := by
  rw [affineSpacePhase_alternatingTrace B k ℓ ψ p a card m F z jc aux E]
  rw [finsum_eq_single _ (m : ℤ)]
  · simp [neg_one_pow_eq_ite]
  · intro i hi
    have := off i hi
    rw [Subsingleton.elim (_ ^ Module.finrank k E : Module.End ℚ_[ℓ] _) 0, map_zero, mul_zero]

end DimensionGrowth
