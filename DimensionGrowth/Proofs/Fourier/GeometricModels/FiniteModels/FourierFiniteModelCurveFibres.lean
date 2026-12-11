/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierSeparableCurveBound
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.PolynomialAlgebra

/-! Geometric fibres of a finite affine model projected along one polynomial
coordinate, including the fibres over imperfect separably closed fields. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped TensorProduct
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {A : Type} [CommRing A] {E : Type} [Field E] (t : Spec (.of E) ⟶ Spec (.of A))
local notation "π₁" => Spec.map (CommRingCat.ofHom (C : A →+* A[X]))

/-- The underlying scheme of the coordinate projection after any field
base change is the polynomial line over the given field. -/
def fourierPolynomialProjection_fibreIso : pullback (π₁) t ≅ Spec (.of E[X]) := by
  let φ := Spec.preimage t
  let : Algebra A E := φ.hom.toAlgebra
  let e : A[X] ⊗[A] E ≃ₐ[A] E[X] :=
    (Algebra.TensorProduct.comm A A[X] E).trans ((polyEquivTensor A E).symm.restrictScalars A)
  exact pullback.congrHom rfl (Spec.map_preimage t).symm ≪≫ pullbackSpecIso A A[X] E ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op

variable {T : Scheme.{0}} (p : T ⟶ Spec (.of A[X])) [IsFinite p]

/-- The original projection of any finite model has all geometric fibres
finite over the actual affine line of the residue field. -/
def fourierFiniteModel_fibreProjection :
    pullback (p ≫ (π₁)) t ⟶ Spec (.of E[X]) :=
  (pullbackRightPullbackFstIso (π₁) t p).inv ≫
    pullback.snd p (pullback.fst (π₁) t) ≫ (fourierPolynomialProjection_fibreIso t).hom

instance fourierFiniteModel_fibreProjection_isFinite : IsFinite (fourierFiniteModel_fibreProjection t p) := by
  unfold fourierFiniteModel_fibreProjection
  infer_instance

/-- Over every separably closed residue field of characteristic different
from two, the ordinary geometric fibre has no binary-power cohomology above one. -/
theorem fourierFiniteModel_geometricFibreBinaryBound [IsSepClosed E] [NeZero (2 : E)] (a : ℕ) :
    FourierAnnihilatorBound (pullback (p ≫ (π₁)) t) (2^a) 1 := by
  let h := Spec.map (CommRingCat.ofHom (C : E →+* E[X]))
  have : LocallyOfFiniteType h := inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap E E[X]))))
  have dim : topologicalKrullDim (Spec (.of E[X])) ≤ 1 := by
    change topologicalKrullDim (PrimeSpectrum E[X]) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
  exact (fourierSeparableAffineCurve_binaryPowerBound h dim a).finite (fourierFiniteModel_fibreProjection t p)

end DimensionGrowth
