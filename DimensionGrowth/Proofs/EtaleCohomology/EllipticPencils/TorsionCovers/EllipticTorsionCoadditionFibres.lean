/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionSpecialization
public import Mathlib.RingTheory.Ideal.GoingDown

/-! Evaluation of the global torsion coaddition on every fibre. A prime
of the tensor square above the generic point specializes to the given
point by flatness. The two inputs and their sum have common integral chart
coordinates on its closure. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [IsDomain R]

/-- Any given field point of a flat algebra factors through the domain
of a generic-point closure. Its fraction field contains the base fraction field. -/
theorem flatPoint_domain {A L : Type} [CommRing A] [Field L] [Algebra R A] [Algebra R L]
    [Module.Flat R A] (v : A →ₐ[R] L) :
    ∃ P : Ideal A, P.IsPrime ∧ Function.Injective (algebraMap R (A ⧸ P)) ∧
      ∃ s : A ⧸ P →ₐ[R] L, s.comp (Ideal.Quotient.mkₐ R P) = v := by
  let Q := RingHom.ker v.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,le,hP,over⟩ := Q.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal R)) (q := Q.under R) bot_le
  refine ⟨P,hP,(RingHom.injective_iff_ker_eq_bot _).mpr ?_,
    Ideal.Quotient.liftₐ P v (fun a ha ↦ le ha),Ideal.Quotient.liftₐ_comp ..⟩
  calc
    RingHom.ker (algebraMap R (A ⧸ P)) = P.under R := by
      ext r
      exact Ideal.Quotient.eq_zero_iff_mem
    _ = ⊥ := (P.over_def (⊥ : Ideal R)).symm

variable (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic) (n : ℕ)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosedIn R K]
local notation "B" => fullAlgebra a b c i half smooth n
local notation "W" => curve a b c
local notation "E" => fieldLayer a b c i half smooth
local notation "μ" => coaddition a b c i half smooth n K

set_option maxHeartbeats 1200000 in
theorem coaddition_geometric (L : Type) [Field L] [Algebra R L] [IsAlgClosed L]
    (v : B ⊗[R] B →ₐ[R] L) :
    letI := twoNeZeroAbove i half L
    E L n (v.comp μ) = E L n (v.comp Algebra.TensorProduct.includeLeft) +
      E L n (v.comp Algebra.TensorProduct.includeRight) := by
  let := twoNeZeroAbove i half L
  let A := B ⊗[R] B
  have : Algebra.Etale R A := Algebra.Etale.comp R B (B ⊗[R] B)
  obtain ⟨P,hP,inj,s,factor⟩ := flatPoint_domain v
  let D := A ⧸ P
  let red : A →ₐ[R] D := Ideal.Quotient.mkₐ R P
  let F := FractionRing D
  let : DecidableEq F := Classical.decEq F
  let j := IsScalarTower.toAlgHom R D F
  have injR : Function.Injective (algebraMap R F) := (IsFractionRing.injective D F).comp inj
  let : Algebra K F := (IsFractionRing.lift (K := K) injR).toAlgebra
  let : IsScalarTower R K F := .of_algebraMap_eq (fun r ↦ (IsFractionRing.lift_algebraMap injR r).symm)
  let := twoNeZeroAbove i half F
  let generic := j.comp red
  let left : B →ₐ[R] A := Algebra.TensorProduct.includeLeft
  let right : B →ₐ[R] A := Algebra.TensorProduct.includeRight
  have gm : W⁄F = curve (j (algebraMap R D a)) (j (algebraMap R D b)) (j (algebraMap R D c)) := by
    rw [j.commutes,j.commutes,j.commutes]
    exact map_curve _ _ _ _
  have sm : W⁄L = curve (s (algebraMap R D a)) (s (algebraMap R D b)) (s (algebraMap R D c)) := by
    rw [s.commutes,s.commutes,s.commutes]
    exact map_curve _ _ _ _
  have gsum : E F n (generic.comp μ) = E F n (generic.comp left) + E F n (generic.comp right) := by
    have computed := (coaddition_unique a b c i half smooth n K).exists.choose_spec F generic
    change generic.comp μ = fieldSum a b c i half smooth n F generic at computed
    rw [computed]
    exact fieldSum_spec a b c i half smooth n F generic
  rw [← factor]
  apply Subtype.ext
  exact (integralPair_sum (IsFractionRing.injective D F) gm sm
    (fieldLayer_integralPair a b c i half smooth j s n (red.comp left))
    (fieldLayer_integralPair a b c i half smooth j s n (red.comp right))
    (fieldLayer_integralPair a b c i half smooth j s n (red.comp μ))
    (congrArg Subtype.val gsum).symm).symm

/-- The coaddition agrees with the group law over the residue field itself,
as elliptic points inject after passage to its algebraic closure. -/
theorem coaddition_field (L : Type) [Field L] [Algebra R L] (x y : B →ₐ[R] L) :
    letI := twoNeZeroAbove i half L
    E L n ((Algebra.TensorProduct.productMap x y).comp μ) = E L n x + E L n y := by
  let := twoNeZeroAbove i half L
  let Ω := AlgebraicClosure L
  let : DecidableEq Ω := Classical.decEq Ω
  let := twoNeZeroAbove i half Ω
  let f := IsScalarTower.toAlgHom R L Ω
  let v := Algebra.TensorProduct.productMap x y
  have h := coaddition_geometric a b c i half smooth n K Ω (f.comp v)
  have nat (w : B →ₐ[R] L) := fieldLayer_natural a b c i half smooth f n w
  apply Subtype.ext
  apply Affine.Point.map_injective (W' := W) f
  change Affine.Point.map (W' := W) f (E L n (v.comp μ)).val =
    Affine.Point.map (W' := W) f ((E L n x).val + (E L n y).val)
  rw [map_add,← nat,← nat,← nat]
  have hl : v.comp Algebra.TensorProduct.includeLeft = x := Algebra.TensorProduct.productMap_left x y
  have hr : v.comp Algebra.TensorProduct.includeRight = y := Algebra.TensorProduct.productMap_right x y
  simpa only [AlgHom.comp_assoc,hl,hr,AddSubgroup.coe_add] using congrArg Subtype.val h

end DimensionGrowth.EllipticHalving
