/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicProduct
public import Mathlib.RingTheory.TensorProduct.Maps

/-! Scalar extension of the actual ratio conic, keeping both functions
in the phase. This applies to geometric residue fields of the fixed
quadratic level, including its generic points. -/
@[expose] public noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
open RatioChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K E : Type} [Field K] [Field E] [Algebra K E] (U : K)
local notation "u'" => algebraMap K E U
local notation "S" => ratioTorusSource U true
local notation "S'" => ratioTorusSource (u') true
local notation "T" => E ⊗[K] (S)
local notation "v" => lambda U true
local notation "v'" => lambda (u') true
local notation "r" => rho U true
local notation "r'" => rho (u') true
local notation "t" => includeRight (R:=K) (A:=E) (B:=(S))

/-- The scalar-extension equivalence is valid over any extension of
fields, with no nonzero-coefficient or smoothness requirement. -/
theorem singularConic_scalarExtension :
    ∃ e : (T) ≃ₐ[E] (S'), e ((t) (v:S)) = (v':S') ∧ e ((t) (r)) = (r') := by
  let baseE : Algebra E (S') := inferInstance
  let baseK : Algebra K (S') := ((algebraMap E (S')).comp (algebraMap K E)).toAlgebra
  let : SMul E (S') := baseE.toSMul
  let : SMul K (S') := baseK.toSMul
  let : IsScalarTower K E (S') := IsScalarTower.of_algebraMap_eq' (R:=K) («S»:=E) (A:=(S')) rfl
  have target : (r')*(1-(r')) = value U true (v') := by
    have eq := relation (u') true
    change _ = algebraMap K (S') U * (v':S')^2
    rw [IsScalarTower.algebraMap_apply K E (S')]
    exact eq
  let α := fromCoordinates U true (v') (r') target
  let eval := liftEquivRight K E (S) (S')
  let f := eval α
  have fi (a : S) : f ((t) a) = α a := by simp [f,eval]
  have fρ : f ((t) (r)) = (r') := (fi (r)).trans (fromCoordinates_rho ..)
  have flam : f ((t) (v:S)) = (v':S') := (fi (v:S)).trans (congrArg Units.val (fromCoordinates_lambda U true _ _ target))
  let w := (v).map (t).toRingHom.toMonoidHom
  have source : (t) (r) * (1-(t) (r)) = value (u') true w := by
    have eq := congrArg (t) (relation U true)
    change _ = algebraMap E (T) (u') * ((t) (v:S))^2
    change (t) (_ * _) = (t) (algebraMap K (S) U * (v:S)^2) at eq
    rw [map_mul,map_sub,map_one,map_mul,(t).commutes,map_pow,IsScalarTower.algebraMap_apply K E (T)] at eq
    exact eq
  let g := fromCoordinates (u') true w ((t) (r)) source
  have gρ : g (r') = (t) (r) := fromCoordinates_rho .. 
  have glam : g (v':S') = (t) (v:S) := congrArg Units.val (fromCoordinates_lambda (u') true _ _ source)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_,flam,fρ⟩
  · apply hom_ext (u') true
    · apply Units.ext
      change f (g (v':S')) = (v':S')
      rw [glam,flam]
    · change f (g (r')) = (r')
      rw [gρ,fρ]
  · apply (liftEquivRight K E (S) (T)).symm.injective
    apply hom_ext U true
    · apply Units.ext
      change g (f ((t) (v:S))) = (t) (v:S)
      rw [flam,glam]
    · change g (f ((t) (r))) = (t) (r)
      rw [fρ,gρ]

end DimensionGrowth.CubicRatio
