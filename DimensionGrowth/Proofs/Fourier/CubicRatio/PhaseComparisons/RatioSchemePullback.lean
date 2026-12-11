/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusBranch
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! Connectedness of the actual scheme pullbacks along both quadratic ratio maps. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct
namespace DimensionGrowth

universe u

/-- Connectedness of affine scalar extensions implies that pullback along `Spec S → Spec R`
preserves *all* connected finite étale covers. The source of the cover can be any scheme. -/
theorem ratio_connectedPullback_of_tensor (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (tensor : ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
      [ConnectedSpace (PrimeSpectrum B)], ConnectedSpace (PrimeSpectrum (B ⊗[R] S)))
    (Y : Scheme.{u}) (f : Y ⟶ Spec (.of R)) [IsFinite f] [Etale f] [ConnectedSpace Y] :
    ConnectedSpace (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R S))) : Scheme.{u}) := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  let B := (Γ(Y, ⊤) : Type u)
  let φ : CommRingCat.of R ⟶ Γ(Y, ⊤) := Spec.preimage (Y.isoSpec.inv ≫ f)
  let _ : Algebra R B := φ.hom.toAlgebra
  let f' := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hφ : f' = Y.isoSpec.inv ≫ f := Spec.map_preimage _
  have : Module.Finite R B := RingHom.finite_algebraMap.mp <| by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
    change IsFinite f'
    rw [hφ]
    infer_instance
  have : Algebra.Etale R B := RingHom.etale_algebraMap.mp <| by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap R B))).mp
    change Etale f'
    rw [hφ]
    infer_instance
  have : ConnectedSpace (PrimeSpectrum B) :=
    (Scheme.homeoOfIso Y.isoSpec).connectedSpace_iff.mp inferInstance
  have : ConnectedSpace (Spec (.of (B ⊗[R] S))) := tensor B
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let e := asIso (pullback.map f' g f g Y.isoSpec.inv (𝟙 _) (𝟙 _) (by simp [hφ]) (by simp))
  exact (Scheme.homeoOfIso ((pullbackSpecIso R B S).symm ≪≫ e)).connectedSpace_iff.mp inferInstance

/-- The two choices give the right hand sides of `ρ(1−ρ)=c` on the torus. -/
def ratioTorusCoefficient {k : Type u} [Field k] (U : k) (conic : Bool) : LaurentPolynomial k :=
  if conic then LaurentPolynomial.C U * LaurentPolynomial.T 1 ^ 2
  else LaurentPolynomial.C U * LaurentPolynomial.T (-1)

/-- The pulled-back coordinate ring of either ratio curve is a domain for every connected
finite étale algebra on the torus. -/
theorem ratioTorus_tensorDomain {k : Type u} [Field k] [IsAlgClosed k] (U : k) (hU : U ≠ 0)
    (odd : (2 : k) ≠ 0) (conic : Bool) (B : Type u) [CommRing B] [Algebra (LaurentPolynomial k) B]
    [Module.Finite (LaurentPolynomial k) B] [Algebra.Etale (LaurentPolynomial k) B]
    [ConnectedSpace (PrimeSpectrum B)] :
    IsDomain (B ⊗[LaurentPolynomial k] AdjoinRoot (X ^ 2 - (X - C (ratioTorusCoefficient U conic)))) := by
  let q : Polynomial (LaurentPolynomial k) := X ^ 2 - (X - C (ratioTorusCoefficient U conic))
  have : IsDomain (AdjoinRoot (q.map (algebraMap (LaurentPolynomial k) B))) := by
    have mapped : q.map (algebraMap (LaurentPolynomial k) B) =
        X ^ 2 - (X - C (algebraMap (LaurentPolynomial k) B (ratioTorusCoefficient U conic))) := by
      simp [q]
    rw [mapped]
    cases conic with
    | false => exact ratioTorus_firstPullback B U hU odd
    | true => exact ratioTorus_conicPullback B U hU odd
  let e := AdjoinRoot.algebraTensorAlgEquiv B q
  exact e.injective.isDomain e.toRingHom

/-- Both ratio maps preserve connected finite étale covers of the punctured line.
This is the geometric connected-cover criterion in SGA 1, Exposé V, Proposition 6.9. -/
theorem ratioTorus_schemePullback {k : Type u} [Field k] [IsAlgClosed k] (U : k) (hU : U ≠ 0)
    (odd : (2 : k) ≠ 0) (conic : Bool) (Y : Scheme.{u}) (f : Y ⟶ Spec (.of (LaurentPolynomial k)))
    [IsFinite f] [Etale f] [ConnectedSpace Y] :
    ConnectedSpace (pullback f (Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial k)
      (AdjoinRoot (X ^ 2 - (X - C (ratioTorusCoefficient U conic))))))) : Scheme.{u}) := by
  apply ratio_connectedPullback_of_tensor
  intro B _ _ _ _ _
  have := ratioTorus_tensorDomain U hU odd conic B
  infer_instance

end DimensionGrowth
