/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierFunctionFieldAffineSurface
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedBoundary
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Vanishing at the punctured boundary for affine charts with surface generic fibre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Base change of affine space along an arbitrary map of affine schemes. -/
def fourierAffineCoordinates_baseChangeIso {A B : Type} [CommRing A] [CommRing B]
    (t : Spec (.of B) ⟶ Spec (.of A)) (d : ℕ) :
    pullback (Spec.algebraMap A (MvPolynomial (Fin d) A)) t ≅ Spec (.of (MvPolynomial (Fin d) B)) := by
  let φ := Spec.preimage t
  let : Algebra A B := φ.hom.toAlgebra
  let e : MvPolynomial (Fin d) A ⊗[A] B ≃ₐ[A] MvPolynomial (Fin d) B :=
    (Algebra.TensorProduct.comm A _ B).trans (MvPolynomial.scalarRTensorAlgEquiv.restrictScalars A)
  exact pullback.congrHom rfl (Spec.map_preimage t).symm ≪≫ pullbackSpecIso A _ B ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op

variable {k Ω : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Field Ω] [IsSepClosed Ω]
variable {R : Type} [CommRing R]
local notation "A" => Polynomial k
local notation "L" => RatFunc k
local notation "η" => Spec.algebraMap (Polynomial k) (RatFunc k)
local notation "j₀" => Spec.algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))
local notation "M" => ModuleCat.{0} R

/-- At the zero fibre every punctured-boundary stalk vanishes above three if
the finite-type affine chart has generic fibre of dimension at most two. -/
theorem fourierPuncture_surfaceBoundaryStalk {X : Scheme.{0}} [IsAffine X]
    (π : X ⟶ Spec (.of (Polynomial k))) [LocallyOfFiniteType π] (t : Spec (.of Ω) ⟶ X)
    (dim : topologicalKrullDim (pullback (η) π : Scheme.{0}) ≤ 2)
    (zero : Polynomial.X ∈ ((t ≫ π) default).asIdeal)
    (F : Sheaf (pullback (j₀) π).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 3 < q) :
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj (((push (pullback.snd (j₀) π) R).rightDerived q).obj F)) :=
  fourierPuncture_boundaryStalk_of_affineBound π t 2 3 dim zero F a q ann high
    (fun f _ h ↦ fourierFunctionField_affineSurfaceBound k (RatFunc k) f h a)

local notation "π₂" => Spec.algebraMap (Polynomial k) (MvPolynomial (Fin 2) (Polynomial k))

/-- The three-dimensional affine coordinate chart with two free variables
over the parameter line has zero punctured-boundary stalk in every degree at least four. -/
theorem fourierThreeSpace_puncturedBoundaryStalk (t : Spec (.of Ω) ⟶ Spec (.of (MvPolynomial (Fin 2) (Polynomial k))))
    (zero : Polynomial.X ∈ ((t ≫ (π₂)) default).asIdeal)
    (F : Sheaf (pullback (j₀) (π₂)).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 3 < q) :
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj (((push (pullback.snd (j₀) (π₂)) R).rightDerived q).obj F)) := by
  have : LocallyOfFiniteType (π₂) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (A) (MvPolynomial (Fin 2) (A))))
  apply fourierPuncture_surfaceBoundaryStalk (π₂) t _ zero F a q ann high
  let e := pullbackSymmetry (η) (π₂) ≪≫ fourierAffineCoordinates_baseChangeIso (η) 2
  rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 2) (L))) ≤ 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

end DimensionGrowth
