/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveChartCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicFrame
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPolynomialTower
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

/-! After the conic substitution in `Claim.cubicRatio`, the scheme cut out by the
coefficient of the free variable is the product with a fixed binary
quadratic level, including its original scheme structure. -/
@[expose] public noncomputable section
open Algebra.TensorProduct MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
open RatioChart BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
variable {K : Type} [Field K] (U : K)
local notation "S" => ratioTorusSource U true
local notation "v" => (lambda U true : S)
local notation "coeff" => (algebraMap K (S))
local notation "lift" P:arg => MvPolynomial.map (coeff) P
local notation "I" Q:arg s:arg => Ideal.span ({Q+C s} : Set (Poly K 2))
local notation "J" Q:arg s:arg => Ideal.span ({C (v) * lift (Q+C s)} : Set (Poly (S) 2))

/-- The parameter λ is a unit on the original ratio conic and the
slope is exactly λ(Q+l₀). Quotienting its ideal commutes with scalar
extension from the fixed plane curve to this conic. -/
def singularConic_levelProduct (Q : Poly K 2) (s : K) :
    (S) ⊗[K] (Poly K 2 ⧸ I Q s) ≃ₐ[(S)] Poly (S) 2 ⧸ J Q s := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=Fin 2) K (S)
  let t := includeRight (R:=K) (A:=(S)) (B:=Poly K 2)
  have comp : e.toRingHom.comp t.toRingHom = MvPolynomial.map (coeff) := by
    apply RingHom.ext
    intro f
    change MvPolynomial.algebraTensorAlgEquiv K (S) (1 ⊗ₜ[K] f) = _
    rw [algebraTensorAlgEquiv_tmul,one_smul]
  refine (tensorQuotientEquiv (R:=K) (S) (Poly K 2) (S) (I Q s)).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change (J Q s) = ((I Q s).map t.toRingHom).map e.toRingHom
  rw [Ideal.map_map,comp,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_mul_left_unit ((lambda U true).isUnit.map (MvPolynomial.C : (S) →+* Poly (S) 2))]

/-- The product equivalence identifies every original polynomial on
the quadratic level, including the cubic-plus-linear residual phase. -/
theorem singularConic_levelProduct_tmul (Q : Poly K 2) (s : K) (a : S) (P : Poly K 2) :
    singularConic_levelProduct U Q s (a ⊗ₜ[K] DFunLike.coe (Ideal.Quotient.mk (I Q s)) P) =
      a • DFunLike.coe (Ideal.Quotient.mk (J Q s)) (lift P) := by
  simp [singularConic_levelProduct,tensorQuotientEquiv_apply_tmul]
  exact map_smul (Ideal.Quotient.mkₐ (S) (J Q s)).toLinearMap a _

/-- The phase on the fixed-level product pulls the affine coefficient
of λ from the binary level and that of ρ from the conic itself. -/
theorem singularConic_levelProduct_residual (Q B : Poly K 2) (s κ : K) :
    singularConic_levelProduct U Q s
      (((v) ⊗ₜ[K] DFunLike.coe (Ideal.Quotient.mk (I Q s)) B) -
        (((coeff) κ * rho U true) ⊗ₜ[K] (1 : Poly K 2 ⧸ I Q s))) =
      DFunLike.coe (Ideal.Quotient.mk (J Q s)) (C (v) * lift B - C ((coeff) κ * rho U true)) := by
  let j := Ideal.Quotient.mkₐ (S) (J Q s)
  rw [map_sub,singularConic_levelProduct_tmul]
  rw [←(Ideal.Quotient.mk (I Q s)).map_one,singularConic_levelProduct_tmul]
  change (v) • j (lift B) - ((coeff) κ * rho U true) • j (lift (1 : Poly K 2)) = j _
  have sc (a : S) (f : Poly (S) 2) : a • j f = j (C a * f) :=
    (map_smul j.toLinearMap a f).symm.trans (congrArg j (smul_eq_C_mul f a))
  rw [sc,sc,map_one,mul_one,map_sub]

end DimensionGrowth.CubicRatio
