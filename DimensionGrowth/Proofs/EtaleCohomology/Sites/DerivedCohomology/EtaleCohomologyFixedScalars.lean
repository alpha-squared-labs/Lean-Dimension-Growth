/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyScalars
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.CategoryTheory.Sites.Preadditive
import Mathlib.Algebra.Ring.GeomSum

/-! A scalar of order invertible in the coefficient ring fixes a
cohomology group if it fixes the two adjacent groups in an exact
sequence. This applies to finite coefficient filtrations even when
global sections fail to lift across the reduction maps. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

variable {A : Type} [CommRing A]

theorem fixedScalar_of_exact_image {L M N : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module A L] [Module A M] [Module A N] (f : L →ₗ[A] M) (g : M →ₗ[A] N)
    (lift : ∀ y, g y = 0 → ∃ z, f z = y) {u : A} {p : ℕ}
    (order : u^p = 1) (unit : IsUnit (p : A))
    (left : ∀ x : L, u • x = x) (right : ∀ x : N, u • x = x) (x : M) : u • x = x := by
  let y := u • x - x
  have zero : g y = 0 := by simp only [y, map_sub, map_smul, right, sub_self]
  obtain ⟨z, hz⟩ := lift y zero
  have hy : u • y = y := hz ▸ ((f.map_smul u z).symm.trans (congrArg f (left z)))
  have power (i : ℕ) : u^i • y = y := by
    induction i with
    | zero => rw [pow_zero, one_smul]
    | succ i ih => rw [pow_succ, mul_smul, hy, ih]
  have orbit : (∑ i ∈ Finset.range p, u^i) • y = (p : A) • y := by
    rw [Finset.sum_smul]
    simp only [power, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have diff : y = (u-1) • x := by rw [sub_smul, one_smul]
  have killed : (p : A) • y = 0 := by
    rw [← orbit, diff, smul_smul, geom_sum_mul, order, sub_self, zero_smul]
  exact sub_eq_zero.mp (unit.smul_eq_zero.mp killed)

variable {X : Scheme.{0}}
local notation "J" => X.smallEtaleTopology
set_option quotPrecheck false in
local notation "U" => sheafCompose J (forget₂ (ModuleCat.{0} A) AddCommGrpCat.{0})

/-- Cohomology of a morphism of sheaves over the common coefficient ring. -/
def cohomologyLinearMap {F G : Sheaf J (ModuleCat.{0} A)} (a : F ⟶ G) (j : ℕ) :
    moduleCohomology F j →ₗ[A] moduleCohomology G j where
  __ := Sheaf.H.map ((U).map a) j
  map_smul' r x := by
    have comm : (coefficientEnd F r).asHom ≫ (U).map a = (U).map a ≫ (coefficientEnd G r).asHom := by
      apply Sheaf.hom_ext
      ext W y
      exact (a.hom.app W).hom.map_smul r y
    exact (Sheaf.H.map_comp_apply (coefficientEnd F r).asHom ((U).map a) x).symm.trans
      ((congrArg (fun v ↦ Sheaf.H.map v j x) comm).trans (Sheaf.H.map_comp_apply _ _ x))

/-- In applying the exact cohomology sequence only exactness at the
middle term in degree `j` is used. -/
theorem cohomology_fixedScalar_of_shortExact (S : ShortComplex (Sheaf J (ModuleCat.{0} A)))
    (short : (S.map (U)).ShortExact) (j : ℕ) {u : A} {p : ℕ}
    (order : u^p = 1) (unit : IsUnit (p : A))
    (left : ∀ x : moduleCohomology S.X₁ j, u • x = x)
    (right : ∀ x : moduleCohomology S.X₃ j, u • x = x) :
    ∀ x : moduleCohomology S.X₂ j, u • x = x :=
  fixedScalar_of_exact_image (cohomologyLinearMap S.f j) (cohomologyLinearMap S.g j)
    (fun y hy ↦ Sheaf.H.longSequence_exact₂ short y hy) order unit left right

end DimensionGrowth.EtaleCompactSections
