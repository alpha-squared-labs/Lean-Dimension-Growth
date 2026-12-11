/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalRetract
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderLevelTensor
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticOrderLimit
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients

/-! The universal integral character uses the finite free scalar extension
of the ordinary dyadic coefficient tower, with every reduction preserved. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k]
local notation "Λ" => Integral k
local notation "Z₂" => ℤ_[2]
local notation "J₀" => Ideal.span ({(2:Z₂)} : Set Z₂)
local notation "Zlev" n:arg => ModuleCat.of Z₂ (Z₂ ⧸ (J₀)^n)
local notation "ext₀" => ModuleCat.extendScalars.{0,0,0} (algebraMap Z₂ (Λ))

def universalLevelIso (n : ℕ) : EndpointOrthogonality.regularLevelModule k n ≅ (ext₀).obj (Zlev n) := by
  let : Algebra (Λ) (Level k n) := (modPow k n).toAlgebra
  have eq : (RingHom.ker (modPow k n)) = ((J₀)^n).map (algebraMap Z₂ (Λ)) := by
    rw [modPow_kernel_eq,Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat]
  let a := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId (Λ) (Level k n)) (FixedSquareEllipticOpen.modPow_surjective n)
  let j := Ideal.quotientEquivAlgOfEq (Λ) eq
  let t := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Λ) ((J₀)^n)
  exact ((((a.symm.trans j).trans t).toLinearEquiv).trans
    (EtaleLinearHom.extendScalarsTensor Z₂ (Λ) (Zlev n)).symm).toModuleIso

theorem universalLevelIso_mk (n : ℕ) (z : Λ) :
    (universalLevelIso k n).hom (modPow k n z : Level k n) = z ⊗ₜ[Z₂,algebraMap Z₂ (Λ)] (1 : Z₂ ⧸ (J₀)^n) := by
  let : Algebra (Λ) (Level k n) := (modPow k n).toAlgebra
  let a := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId (Λ) (Level k n)) (FixedSquareEllipticOpen.modPow_surjective n)
  have h : a.symm (modPow k n z) = Ideal.Quotient.mk _ z := a.symm_apply_apply (Ideal.Quotient.mk _ z)
  apply (EtaleLinearHom.extendScalarsTensor Z₂ (Λ) (Zlev n)).injective
  let eq : (RingHom.ker (modPow k n)) = ((J₀)^n).map (algebraMap Z₂ (Λ)) := by
    rw [modPow_kernel_eq,Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat]
  let j := Ideal.quotientEquivAlgOfEq (Λ) eq
  let t := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Λ) ((J₀)^n)
  let e := EtaleLinearHom.extendScalarsTensor Z₂ (Λ) (Zlev n)
  change e (e.symm (t (j (a.symm (modPow k n z))))) = _
  rw [e.apply_symm_apply,EtaleLinearHom.extendScalarsTensor_tmul]
  rw [h]
  rfl

def universalLevelTowerIso :
    positivePrecision ⋙ EndpointOrthogonality.regularCoefficientDiagram k ≅ EtaleSpecialization.coefficientTower 2 ⋙ (ext₀) := by
  let f : positivePrecision ⋙ EndpointOrthogonality.regularCoefficientDiagram k ⟶ EtaleSpecialization.coefficientTower 2 ⋙ (ext₀) :=
    NatTrans.ofOpSequence (fun n ↦ (universalLevelIso k (n+1)).hom) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := FixedSquareEllipticOpen.modPow_surjective (k := k) (n+2) x
      change (universalLevelIso k (n+1)).hom (reduce k (Nat.le_succ (n+1)) (modPow k (n+2) z)) =
        (ext₀).map _ ((universalLevelIso k (n+2)).hom (modPow k (n+2) z))
      have step : reduce k (Nat.le_succ (n+1)) (modPow k (n+2) z) = modPow k (n+1) z :=
        DFunLike.congr_fun (reduce_comp_modPow k (Nat.le_succ (n+1))) z
      rw [step,
        universalLevelIso_mk,universalLevelIso_mk,ModuleCat.ExtendScalars.map_tmul]
      simp only [EtaleSpecialization.coefficientTower,Functor.ofOpSequence_map_homOfLE_succ]
      rfl)
  have (n : ℕᵒᵖ) : IsIso (f.app n) := (universalLevelIso k (n.unop+1)).isIso_hom
  let := NatIso.isIso_of_isIso_app f
  exact asIso f

end DimensionGrowth.Deligne
