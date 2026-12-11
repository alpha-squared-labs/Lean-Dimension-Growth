/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! In characteristic zero the differentials of independent coordinate
functions remain independent in the function field. -/

public noncomputable section
open Module MvPolynomial KaehlerDifferential
namespace DimensionGrowth

/-- The differentials of a separating transcendence basis are independent
in any characteristic. -/
theorem separatingBasis_differentials {k L ι : Type} [Field k] [Field L] [Algebra k L]
    {x : ι → L} (basis : IsTranscendenceBasis k x)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) L] :
    LinearIndependent L (fun i ↦ D k L (x i)) := by
  let P := MvPolynomial ι k
  let E := IntermediateField.adjoin k (Set.range x)
  let e := basis.1.aevalEquivField
  let f : P →ₐ[k] E := e.toAlgHom.comp (IsScalarTower.toAlgHom k P (FractionRing P))
  let : Algebra P E := f.toAlgebra
  let : Algebra P L := (aeval x).toAlgebra
  have tower : IsScalarTower P E L := IsScalarTower.of_algebraMap_eq fun a ↦
    (basis.1.aevalEquivField_algebraMap_apply_coe a).symm
  have kTower : IsScalarTower k P L := IsScalarTower.of_algebraMap_eq fun a ↦ ((aeval x).commutes a).symm
  have frac : IsFractionRing P E := IsFractionRing.of_algEquiv
    (AlgEquiv.ofCommutes e.toRingEquiv fun _ ↦ rfl)
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  have : Algebra.FormallyEtale P E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P L := Algebra.FormallyEtale.comp P E L
  let b := (isBaseChange_of_formallyEtale k P L).basis (mvPolynomialBasis k ι)
  have coeff (i : ι) : b i = D k L (x i) := by
    rw [show b i = _ from IsBaseChange.basis_apply ..,mvPolynomialBasis_apply,map_D]
    exact congrArg (D k L) (aeval_X (R := k) x i)
  exact (show (b : ι → _) = _ from funext coeff) ▸ b.linearIndependent

theorem transcendenceBasis_differentials {k L ι : Type} [Field k] [Field L] [Algebra k L]
    [CharZero k] {x : ι → L} (basis : IsTranscendenceBasis k x) :
    LinearIndependent L (fun i ↦ D k L (x i)) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mpr basis.isAlgebraic
  exact separatingBasis_differentials basis

theorem independentCoordinate_differentials {k L ι : Type} [Field k] [Field L] [Algebra k L]
    [CharZero k] {x : ι → L} (ind : AlgebraicIndependent k x) :
    LinearIndependent L (fun i ↦ D k L (x i)) := by
  obtain ⟨T,sub,basis⟩ := exists_isTranscendenceBasis_superset ind.to_subtype_range
  let j (i : ι) : T := ⟨x i,sub ⟨i,rfl⟩⟩
  exact (transcendenceBasis_differentials basis).comp j
    (fun _ _ h ↦ ind.injective (congrArg Subtype.val h))

end DimensionGrowth
