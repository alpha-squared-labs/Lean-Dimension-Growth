/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSchemeMonodromy
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCharacterAdd
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.BaseChange

/-! Addition of phase functions on the scheme fundamental group. The
proof evaluates a single group element on a simultaneous lift of the two
covers. It applies to every connected affine base over the finite field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open Stacks.ArtinSchreier
open DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
namespace DimensionGrowth.PhasePair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] {A : Type} [CommRing A] [Algebra k A]
variable (x : GeometricPoint (Spec (.of A)))
variable [ConnectedSpace (Spec (.of A))]
local notation "lift" t:arg => fibreLift (k := k) t x
local notation "χ" t:arg => (torsorCover k A t).character x (lift t)

variable {K : Type*} [CommMonoid K] (ψ : AddChar k K)

/-- The rank-one scalar representation used by the phase sheaf. -/
abbrev phaseScalar (t : A) := ψ.toMonoidHom.toHomUnits.comp ((χ t)⁻¹)

theorem phaseScalar_add (r s : A) : phaseScalar k x ψ (r+s) = phaseScalar k x ψ r * phaseScalar k x ψ s := by
  ext σ : 1
  change ψ.toMonoidHom.toHomUnits (((χ (r+s)) σ)⁻¹) =
      ψ.toMonoidHom.toHomUnits (((χ r) σ)⁻¹) * ψ.toMonoidHom.toHomUnits (((χ s) σ)⁻¹)
  have add : (χ (r+s)) σ = (χ r) σ * (χ s) σ :=
    Multiplicative.toAdd.injective (toAdd_character_add x (lift r) (lift s) (lift (r+s)) σ)
  rw [add, mul_inv, map_mul]

theorem phaseScalar_zero : phaseScalar k x ψ (0 : A) = 1 := by
  have h := phaseScalar_add k x ψ (0 : A) 0
  rw [zero_add] at h
  exact (mul_right_inj (phaseScalar k x ψ (0 : A))).mp ((mul_one _).trans h).symm

theorem phaseScalar_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    phaseScalar k x ψ (∑ i ∈ s, f i) = ∏ i ∈ s, phaseScalar k x ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,phaseScalar_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,phaseScalar_add,ih]

/-- Pullback along a map of affine bases composes the scalar with its
homomorphism of fundamental groups. The character is independent of the
choice of lift used to define the finite torsor. -/
theorem phaseScalar_map {R : Type} [CommRing R] [Algebra k R] [ConnectedSpace (Spec (.of R))]
    (φ : R →ₐ[k] A) (t : R) :
    let f := Spec.map (CommRingCat.ofHom φ.toRingHom)
    phaseScalar k x ψ (φ t) = (phaseScalar k (x.map f) ψ t).comp
      (etaleFundamentalGroupMap f x).toMonoidHom := by
  let f := Spec.map (CommRingCat.ofHom φ.toRingHom)
  ext σ : 1
  apply congrArg (fun a : Multiplicative k ↦ ψ.toMonoidHom.toHomUnits a⁻¹)
  rw [torsorCover_character_map k t φ x (lift (φ t)) σ]
  apply Multiplicative.toAdd.injective
  apply (torsorCover k R t).fiberDiff_smul_eq

/-- For separated polynomials the monodromy is the product of the
one-variable monodromies pulled back by the coordinate morphisms. -/
theorem separatedPhaseScalar {ι : Type*} [Fintype ι] (u : ι → A) (P : ι → Polynomial k) :
    phaseScalar k x ψ (∑ i, Polynomial.aeval (u i) (P i)) =
      ∏ i, let f := Spec.map (CommRingCat.ofHom (Polynomial.aeval (u i)).toRingHom)
        (phaseScalar k (x.map f) ψ (P i)).comp (etaleFundamentalGroupMap f x).toMonoidHom := by
  rw [phaseScalar_sum]
  exact Finset.prod_congr rfl fun i _ ↦ phaseScalar_map k x ψ _ _

end DimensionGrowth.PhasePair
