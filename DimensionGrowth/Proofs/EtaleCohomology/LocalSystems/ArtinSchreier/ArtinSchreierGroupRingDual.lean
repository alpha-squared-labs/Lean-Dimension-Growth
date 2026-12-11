/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients
public import Mathlib.Algebra.MonoidAlgebra.Module

/-! The finite character group ring is self-dual over its ordinary
coefficient ring. Taking the coefficient at the identity converts a
group-ring-valued global functional into the ordinary linear functional
used in finite-coefficient étale duality. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients

variable {R G M : Type} [CommRing R] [CommGroup G] [Fintype G] [AddCommGroup M]
  [Module R M] [Module (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G) M]
local notation "Λ" => MonoidAlgebra R G

/-- The trace form on the group ring takes the coefficient of the identity. -/
def identityCoefficient (R G : Type) [CommRing R] [CommGroup G] : MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.lapply (1 : G)).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

def recoverGroupValue (f : M →ₗ[R] R) (x : M) : Λ :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm (fun g : G ↦ f ((MonoidAlgebra.of R G g⁻¹) • x)))

omit [IsScalarTower R Λ M] in
theorem recoverGroupValue_coeff (f : M →ₗ[R] R) (x : M) (g : G) :
    (recoverGroupValue f x : Λ).coeff g = f ((MonoidAlgebra.of R G g⁻¹) • x) := rfl

def recoverBaseLinear (f : M →ₗ[R] R) : M →ₗ[R] Λ where
  toFun := recoverGroupValue f
  map_add' x y := by
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    change f ((MonoidAlgebra.of R G g⁻¹) • (x+y)) = f ((MonoidAlgebra.of R G g⁻¹) • x) +
      f ((MonoidAlgebra.of R G g⁻¹) • y)
    rw [smul_add,map_add]
  map_smul' r x := by
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    change f ((MonoidAlgebra.of R G g⁻¹) • (r • x)) = r • f ((MonoidAlgebra.of R G g⁻¹) • x)
    rw [← IsScalarTower.algebraMap_smul Λ r x,← mul_smul,mul_comm,mul_smul,
      IsScalarTower.algebraMap_smul, map_smul]

/-- Reconstruct the group-ring-valued functional by reading the ordinary
functional on the inverse translates of its argument. -/
def groupValuedFunctional (f : M →ₗ[R] R) : M →ₗ[Λ] Λ where
  __ := (recoverBaseLinear f : M →ₗ[R] Λ).toAddHom
  map_smul' a x := by
    change recoverBaseLinear f (a • x) = a * (recoverBaseLinear f x : Λ)
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro u
      change (recoverGroupValue f ((MonoidAlgebra.of R G g) • x) : Λ).coeff u =
        (MonoidAlgebra.single g 1 * recoverGroupValue f x : Λ).coeff u
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, recoverGroupValue_coeff, recoverGroupValue_coeff,
        ← mul_smul, ← map_mul, mul_inv_rev, inv_inv]
    | add a b ha hb => rw [add_smul,map_add,ha,hb,add_mul]
    | smul r a ha => rw [smul_assoc,map_smul,ha,smul_mul_assoc]

/-- The relative and ordinary duals of any module over the group ring are
canonically linearly equivalent over the ordinary coefficient ring. -/
def groupRingDualEquiv : (M →ₗ[Λ] Λ) ≃ₗ[R] (M →ₗ[R] R) where
  toFun f := (identityCoefficient R G).comp (f.restrictScalars R)
  invFun := groupValuedFunctional
  left_inv f := by
    apply LinearMap.ext
    intro x
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    change (f ((MonoidAlgebra.of R G g⁻¹) • x)).coeff 1 = (f x).coeff g
    rw [map_smul,smul_eq_mul]
    change (MonoidAlgebra.single g⁻¹ 1 * f x : Λ).coeff 1 = _
    simp
  right_inv f := by
    apply LinearMap.ext
    intro x
    change f ((MonoidAlgebra.of R G (1 : G)⁻¹) • x) = f x
    rw [inv_one,(MonoidAlgebra.of R G).map_one,one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison is natural in a group-ring-linear map of torsion fibres. -/
theorem groupRingDualEquiv_comp {N : Type} [AddCommGroup N] [Module R N] [Module Λ N]
    [IsScalarTower R Λ N] (f : N →ₗ[Λ] Λ) (u : M →ₗ[Λ] N) :
    groupRingDualEquiv (f.comp u) = (groupRingDualEquiv f).comp (u.restrictScalars R) := rfl

theorem groupValuedFunctional_fixed (f : M →ₗ[R] R) (u : M →ₗ[Λ] M)
    (fixed : ∀ x, f (u x) = f x) (x : M) :
    groupValuedFunctional (G := G) f (u x) = groupValuedFunctional (G := G) f x := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  change f ((MonoidAlgebra.of R G g⁻¹) • u x) = f ((MonoidAlgebra.of R G g⁻¹) • x)
  rw [← u.map_smul, fixed]

/-- Reduction respects the ordinary duality trace at each finite precision. -/
theorem identityCoefficient_reduce (k : Type) [Field k] [Fintype k] {m n : ℕ} (h : m ≤ n)
    (x : Level k n) :
    identityCoefficient (ZMod (2^m)) (Multiplicative k) (reduce k h x) =
      (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^m))) (identityCoefficient (ZMod (2^n)) (Multiplicative k) x) := by
  change (MonoidAlgebra.mapRingHom (Multiplicative k) (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2^m))) x).coeff 1 = _
  rw [MonoidAlgebra.coeff_mapRingHom]
  rfl

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
