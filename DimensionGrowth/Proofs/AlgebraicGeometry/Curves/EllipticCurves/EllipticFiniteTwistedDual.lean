/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFiniteTateDual
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTwistedTateRamification
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Universal finite coefficients for the twisted elliptic dual. The
finite-layer action reduces the same inverse-translation character and
precomposes with the inverse action on torsion. Specializing its integral
limit recovers the coefficient representation used at the closed and
geometric generic points. -/

@[expose] public noncomputable section
open Module WeierstrassCurve
open scoped Classical WeierstrassCurve TensorProduct
namespace DimensionGrowth.EllipticArtinSchreier
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {k F Ω : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
  [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [DecidableEq Ω]
  (W : WeierstrassCurve F) {t : F} {z : Ω}
  (root : z ^ Fintype.card k - z = algebraMap F Ω t)

local notation "A" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W⁄Ω))
local notation "T" => twoAdicTate A

omit [DecidableEq Ω] in
private theorem changeCharacter {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (χ : AddChar k R) (η : AddChar k S) (h : ∀ a, φ (χ a) = η a) (g : Gal(Ω/F)) :
    φ (character χ root g : R) = (character η root g : S) :=
  h ((translation root g)⁻¹).toAdd

/-- Integral group-ring-valued functional under the AS-twisted dual action. -/
def integralTwistedAction (g : Gal(Ω/F)) (ℓ : IntegralTateFunctional k A) : IntegralTateFunctional k A :=
  (character (universal k ℤ_[2]) root g : Integral k) • (ℓ.comp (pointTateAction W g⁻¹))

/-- The corresponding functional on the actual finite torsion group. -/
def finiteTwistedAction (g : Gal(Ω/F)) (n : ℕ) (ℓ : FiniteTateFunctional k A n) :
    FiniteTateFunctional k A n :=
  (character (universal k (ZMod (2^n))) root g : Level k n) • (ℓ.comp (torsionLevelAction W n g⁻¹))

theorem reduceTateFunctional_galois (b : CompatibleTateBases A)
    (ℓ : IntegralTateFunctional k A) (g : Gal(Ω/F)) (n : ℕ) :
    reduceTateFunctional b (integralTwistedAction W root g ℓ) n =
      finiteTwistedAction W root g n (reduceTateFunctional b ℓ n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := evaluateLevel_onto b n x
  have act : torsionLevelAction W n g⁻¹ (evaluateLevel A n v) =
      evaluateLevel A n (pointTateAction W g⁻¹ v) := rfl
  rw [reduceTateFunctional_evaluate]
  change modPow k n ((character (universal k ℤ_[2]) root g : Integral k) * ℓ (pointTateAction W g⁻¹ v)) =
    (character (universal k (ZMod (2^n))) root g : Level k n) * reduceTateFunctional b ℓ n _
  rw [act, reduceTateFunctional_evaluate, map_mul]
  exact congrArg (· * _) (changeCharacter root (modPow k n) _ _ (change_universal k _) g)

/-- At every smooth fibre with its actual tower, a coherent family of
twisted finite functionals lifts uniquely, equivariantly, to an integral
functional. This includes the geometric generic fibre. -/
theorem finiteTwistedDual_lifts [IsSepClosed Ω] [NeZero (2:Ω)] [W.IsElliptic]
    (normal : W.a₁ = 0 ∧ W.a₃ = 0) (v : CompatibleFiniteDual k A) :
    ∃! ℓ : IntegralTateFunctional k A,
      (∀ n x, modPow k n (ℓ x) = v.val n (evaluateLevel A n x)) ∧
      (∀ g n x, modPow k n (integralTwistedAction W root g ℓ x) =
        finiteTwistedAction W root g n (v.val n) (evaluateLevel A n x)) := by
  let b := (baseChange_compatibleBases (E := Ω) W normal).some
  obtain ⟨ℓ,hℓ⟩ := (reduceTateDual_bijective (k := k) b).2 v
  have eq (n : ℕ) : reduceTateFunctional b ℓ n = v.val n :=
    congrArg (fun w : CompatibleFiniteDual k A ↦ w.val n) hℓ
  refine ⟨ℓ, ⟨fun n x ↦ (reduceTateFunctional_evaluate b ℓ n x).symm.trans (DFunLike.congr_fun (eq n) _), ?_⟩, ?_⟩
  · intro g n x
    rw [← reduceTateFunctional_evaluate b, reduceTateFunctional_galois, eq]
  · intro y hy
    apply LinearMap.ext
    intro x
    apply modPow_ext k
    intro n
    rw [hy.1, ← reduceTateFunctional_evaluate b ℓ n x, eq]

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

local notation "sp" => specialize k ι ψ
local notation "V" => Dual Coeff (Coeff ⊗[ℤ_[2]] T)
local notation "ρ" => Representation.dual (extendIntegral (pointTateAction (E := Ω) W))

/-- Specialization of an integral functional to the algebraic coefficient
field; on an elementary tensor it multiplies by its coefficient. -/
def specializeTateFunctional (ℓ : IntegralTateFunctional k A) : V :=
  ((MonoidAlgebra.lift ℤ_[2] Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom).toLinearMap.comp ℓ).liftBaseChange Coeff

theorem specializeTateFunctional_galois (g : Gal(Ω/F)) (ℓ : IntegralTateFunctional k A) :
    specializeTateFunctional W ι ψ (integralTwistedAction W root g ℓ) =
      coefficientTwist ρ (character (twoAdicLift ι ψ) root) g (specializeTateFunctional W ι ψ ℓ) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
    change c * sp ((character (universal k ℤ_[2]) root g : Integral k) * ℓ (pointTateAction W g⁻¹ v)) =
      (character (twoAdicLift ι ψ) root g : Coeff) * (c * sp (ℓ (pointTateAction W g⁻¹ v)))
    rw [map_mul, changeCharacter root sp _ _ (specialize_universal k ι ψ) g]
    ring

/-- Extension along the specified character of the integral group ring gives
the entire coefficient dual, including both coordinate functionals. -/
def specializeTateEquiv (b : CompatibleTateBases A) :
    letI := (sp).toAlgebra
    Coeff ⊗[Integral k] IntegralTateFunctional k A ≃ₗ[Coeff] V :=
  letI := (sp).toAlgebra
  let h := (b.integral.constr (M' := Integral k) (Integral k)).symm
  (h.baseChange (Integral k) Coeff _ _).trans
    ((TensorProduct.piScalarRight (Integral k) Coeff Coeff (Fin 2)).trans
      ((b.integral.baseChange Coeff).constr Coeff))

theorem specializeTateEquiv_tmul (b : CompatibleTateBases A) (c : Coeff) (ℓ : IntegralTateFunctional k A) :
    letI := (sp).toAlgebra
    specializeTateEquiv W ι ψ b (c ⊗ₜ[Integral k] ℓ) = c • specializeTateFunctional W ι ψ ℓ := by
  let := (sp).toAlgebra
  apply (b.integral.baseChange Coeff).ext
  intro i
  simp only [specializeTateEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Basis.constr_basis, Basis.constr_symm_apply, LinearMap.smul_apply]
  rw [Basis.baseChange_apply]
  change sp (ℓ (b.integral i)) * c = c * (1 * sp (ℓ (b.integral i)))
  rw [one_mul, mul_comm]

end DimensionGrowth.EllipticArtinSchreier
