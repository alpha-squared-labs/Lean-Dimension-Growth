/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyGeometricParameter
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitTamePowers

/-! Extension of the constants of the geometric parameter trait as in
SGA 7 I, Exp. I, 4.2(ii)(a). Prime-to-p radicals of elements of its
generic field already exist in the tensor product with the algebraic
closure of the original fraction field. -/

@[expose] public noncomputable section
open IsLocalRing DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (k : ℕ)
local notation "G" => geometricParameterRing R k
local notation "K" => FractionRing R
local notation "F" => FractionRing (MvPolynomial (Fin k) K)
local notation "E" => FractionRing G

instance parameterConstantAlgebra : Algebra K E :=
  ((parameterGenericEmbedding R k).comp (algebraMap K F)).toAlgebra

/-- Both maps from the original trait send constants to the same element. -/
theorem parameterGeneric_constant (r : R) :
    algebraMap K E (algebraMap R K r) = algebraMap G E (parameterPolynomialGerm R k (MvPolynomial.C r)) := by
  change parameterGenericEmbedding R k (algebraMap K F (algebraMap R K r)) = _
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin k) K) F]
  simpa only [MvPolynomial.map_C,MvPolynomial.algebraMap_eq] using parameterGenericEmbedding_polynomial R k (MvPolynomial.C r)

/-- Coordinate ring of the geometric generic fibre over the original
trait. The tensor product specifies the two field maps. -/
abbrev parameterConstantExtension := AlgebraicClosure K ⊗[K] E

/-- Every element from the generic field acquires an n-th root after
extension of the constants, for n invertible on the original trait. -/
theorem parameterConstantExtension_root {n : ℕ} (hn : IsUnit (n : R)) (a : E) :
    ∃ z : parameterConstantExtension R k, z^n = Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K) a := by
  let C := parameterConstantExtension R k
  let i : AlgebraicClosure K →ₐ[K] C := Algebra.TensorProduct.includeLeft
  let j : E →ₐ[K] C := Algebra.TensorProduct.includeRight
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨_,_,prime⟩ := geometricParameter_uniformizer R k hπ
  have positive : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (algebraMap R K π)) positive
  have : IsSepClosed (ResidueField G) := geometricGerm_residue_isSepClosed _
  have unit : IsUnit (n : G) := by
    let j₀ : R →+* G := (parameterPolynomialGerm R k).comp MvPolynomial.C
    simpa only [map_natCast] using hn.map j₀
  apply strictTrait_generic_root (A := G) unit prime j.toRingHom (i t) ?_ a
  change i t ^ n = j (algebraMap G E (parameterPolynomialGerm R k (MvPolynomial.C π)))
  rw [← map_pow,ht,← parameterGeneric_constant,i.commutes,j.commutes]

end DimensionGrowth.EtaleNearbyCycles
