/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeFieldCellCut
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSignedSpecialization

/-! The affine source of an original integral-cell pullback factors through
the universal prime-field cell. Its scalar coordinate specializes over the
same parameter chart as its graph coefficients. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p n b ℓ : ℕ} [Fact ℓ.Prime] {K R : Type} [Field K] [CommRing R]
    [Algebra (ZMod ℓ) K] [Algebra K R] [Algebra (ZMod ℓ) R]
    (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
local notation "ar" => p+n+2
local notation "j" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphParameterIndex p n
local notation "S₀" => Poly (IntegralPatternRing (ar) b s) p
local notation "S" => Poly (primePhaseCoefficientRing (m := (ar)) s ℓ) p
local notation "T" => integralSignedCellRing s (ar) a (j)
local notation "A₀" => primeFieldSignedCellRing s a (j) (idx) ℓ
local notation "β" => primeFieldSignedCellParameterMap s a (j) (idx) ℓ
local notation "γ" => primeFieldSignedCellInclusion s a (j) (idx) ℓ
local notation "π" => integralSignedCellProjection s a (j) (idx)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
attribute [local instance] primeFieldCellScalarAlgebra

/-- The lift of the actual affine fibre square keeps the integral graph
map. The multiplier is precisely the image of the prescribed scalar. -/
theorem primeFieldSignedCell_specialization (θ : IntegralPatternRing (ar) b s →+* K)
    (v : K) {V : Scheme.{0}} (c : V ⟶ Spec (.of (Poly K p)))
    (t : (T) →+* R) (f : Spec (.of R) ⟶ V) (w : Poly K p →ₐ[K] R)
    (coord : f ≫ c = sp w.toRingHom)
    (sq : IsPullback (sp t) f (π) (c ≫ sp (MvPolynomial.map (σ := Fin p) θ))) :
    ∃ H : (A₀) →ₐ[ZMod ℓ] R,
      H.toRingHom.comp (γ) = t ∧ H ((β) (C Polynomial.X)) = algebraMap K R v ∧
      IsPullback (sp H.toRingHom) f (sp (β) : Spec (A₀) ⟶ Spec (.of (S))) (c ≫ sp (MvPolynomial.map (σ := Fin p) (primePhaseSpecialization s ℓ θ v))) := by
  let χ := MvPolynomial.map (σ := Fin p) (primePhaseSpecialization s ℓ θ v)
  let α := MvPolynomial.map (σ := Fin p) (primePhaseCoefficientMap (m := (ar)) s ℓ)
  let fac : χ.comp α = MvPolynomial.map θ := (primePhaseSpecialization_parameters s ℓ θ v p).1
  let x : Spec (.of R) ⟶ Spec (.of (S)) := f ≫ c ≫ sp χ
  have comm : (sp t) ≫ (π) = x ≫ (sp α) := by
    rw [sq.w]
    dsimp only [x]
    rw [Category.assoc,Category.assoc,← Spec.map_comp]
    exact congrArg (fun g : (S₀) →+* Poly K p ↦ f ≫ c ≫ sp g) fac.symm
  let base := primeFieldSignedCell_square s a (j) (idx) ℓ
  let l := base.lift (sp t) x comm
  let z := (Spec.preimage l).hom
  have lift_eq : (sp z) = l := Spec.map_preimage l
  have left : (sp z) ≫ (sp (γ)) = sp t := lift_eq ▸ base.lift_fst ..
  have right : (sp z) ≫ (sp (β)) = x := lift_eq ▸ base.lift_snd ..
  let H : (A₀) →ₐ[ZMod ℓ] R := { z with
    commutes' := fun b ↦ DFunLike.congr_fun
      (Subsingleton.elim (z.comp (algebraMap (ZMod ℓ) (A₀))) (algebraMap (ZMod ℓ) R)) b }
  refine ⟨H,?_,?_,?_⟩
  · rw [← Spec.map_comp] at left
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective left)
  · change z ((β) (C Polynomial.X)) = _
    dsimp only [x] at right
    rw [← Category.assoc,coord,← Spec.map_comp,← Spec.map_comp] at right
    have eq := ConcreteCategory.congr_hom (Spec.map_injective right) (C Polynomial.X)
    change z ((β) (C Polynomial.X)) = w (χ (C Polynomial.X)) at eq
    rw [eq]
    dsimp only [χ]
    rw [map_C,primePhaseSpecialization_scalar]
    exact w.commutes v
  · have bottom : (c ≫ (sp χ : _ ⟶ Spec (.of (S)))) ≫ (sp α : _ ⟶ Spec (.of (S₀))) = c ≫ sp (MvPolynomial.map (σ := Fin p) θ) := by
      rw [Category.assoc,← Spec.map_comp]
      exact congrArg (fun g : (S₀) →+* Poly K p ↦ c ≫ sp g) fac
    exact IsPullback.of_right (left.symm ▸ bottom.symm ▸ sq) right base

end DimensionGrowth.Fourier
