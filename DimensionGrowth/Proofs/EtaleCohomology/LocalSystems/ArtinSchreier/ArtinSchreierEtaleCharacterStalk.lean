/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter

/-! The stalk of the small-étale character sheaf is the rank-one module
of equivariant functions on the actual Artin–Schreier fibre. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist

variable {k A Ω Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [CommRing Λ]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)
  (f : A →+* Ω) (compatible : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a)

abbrev sitePointOf := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))
abbrev geometricLifts := (sitePointOf f).fiber.obj (siteObject k r et)
local notation "Φ" => sitePointOf f
local notation "T" => geometricLifts r et f

def rootAtPoint : T ≃ Fibre k (f r) :=
  (geometricPointsEquiv k r et f).trans (pointsEquiv k r f)

/-- Coefficient of a basis vector in a free module on a type. -/
def freeCoefficient {X : Type} (v : (ModuleCat.free Λ).obj X) (x : X) : Λ :=
  let c : X →₀ Λ := v
  c x

include compatible in
/-- On the basis vector of a geometric lift x the weighted deck orbit
has coefficient ψ(a) at its unique translate x+a. -/
theorem normAtPoint_freeMk (x : T) (y : Fibre k (f r)) :
    freeCoefficient ((normAtPoint r et ψ Φ).hom (ModuleCat.freeMk x)) ((rootAtPoint r et f).symm y) =
      ψ (coordinate (rootAtPoint r et f x) y) := by
  let e := rootAtPoint r et f
  have index (a : k) : (Φ).fiber.map (siteDeck k r et a) x = e.symm y ↔
      a = coordinate (e x) y := by
    rw [e.eq_symm_apply]
    change pointsEquiv k r f (geometricPointsEquiv k r et f ((Φ).fiber.map (siteDeck k r et a) x)) = y ↔ _
    rw [geometricPointsEquiv_deck k r et f compatible]
    exact (translateEquiv (e x)).eq_symm_apply.symm
  change freeCoefficient ((normAtPoint r et ψ Φ).hom (ModuleCat.freeMk x)) (e.symm y) = ψ (coordinate (e x) y)
  simp only [normAtPoint, ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [ModuleCat.free_map_apply]
  change (∑ a : k, ψ a • Finsupp.single ((Φ).fiber.map (siteDeck k r et a) x) 1 : T →₀ Λ) (e.symm y) = _
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, index]
  simp

def coordinates : (T →₀ Λ) →ₗ[Λ] (Fibre k (f r) → Λ) where
  toFun c y := c ((rootAtPoint r et f).symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field k] [Algebra k A] [Algebra k Ω] in
theorem coordinates_injective : Function.Injective (coordinates (Λ := Λ) r et f) := by
  intro c d h
  apply Finsupp.ext
  intro x
  have hv := congrFun h (rootAtPoint r et f x)
  change c ((rootAtPoint r et f).symm (rootAtPoint r et f x)) = d ((rootAtPoint r et f).symm
    (rootAtPoint r et f x)) at hv
  simpa only [Equiv.symm_apply_apply] using hv

/-- Extend the equivariant function attached to each geometric lift
linearly to the free module on all lifts. -/
def toLine : (ModuleCat.free Λ).obj T ⟶ ModuleCat.of Λ (coefficientLine ψ (f r)) :=
  ModuleCat.freeDesc (↾fun x ↦ (evaluate ψ (rootAtPoint r et f x)).symm 1)

omit [Algebra k A] in
theorem toLine_freeMk (x : T) :
    (toLine r et ψ f).hom (ModuleCat.freeMk x) = (evaluate ψ (rootAtPoint r et f x)).symm 1 :=
  ModuleCat.freeDesc_apply _ _

theorem toLine_surjective : Function.Surjective (toLine r et ψ f) := by
  obtain ⟨z, hz⟩ := exists_root k Ω (f r)
  let e := rootAtPoint r et f
  let x := e.symm ⟨z, hz⟩
  intro u
  refine ⟨evaluate ψ (e x) u • ModuleCat.freeMk x, ?_⟩
  apply (evaluate ψ (e x)).injective
  change evaluate ψ (e x) ((toLine r et ψ f).hom (_ • _)) = _
  rw [map_smul, map_smul, toLine_freeMk]
  simp [e]

include compatible in
theorem norm_coordinates :
    (coordinates r et f).comp (normAtPoint r et ψ Φ).hom =
      (coefficientLine ψ (f r)).subtype.comp (toLine r et ψ f).hom := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  funext y
  change freeCoefficient ((normAtPoint r et ψ Φ).hom (ModuleCat.freeMk x)) ((rootAtPoint r et f).symm y) =
    ((toLine r et ψ f).hom (ModuleCat.freeMk x)).val y
  rw [normAtPoint_freeMk r et ψ f compatible, toLine_freeMk, evaluate_symm_apply, mul_one]

/-- The image appearing in the actual stalk is exactly the equivariant
line. This works over all commutative coefficient rings. -/
def normRangeLine :
    (normAtPoint r et ψ Φ).hom.range ≃ₗ[Λ] coefficientLine ψ (f r) := by
  let N := (normAtPoint r et ψ Φ).hom
  let s := toLine r et ψ f
  let c := coordinates (Λ := Λ) r et f
  have eq (v) : c (N v) = (s v).val := DFunLike.congr_fun (norm_coordinates r et ψ f compatible) v
  let l := (c.comp N.range.subtype).codRestrict (coefficientLine ψ (f r)) (by
    rintro ⟨w, v, hv⟩
    change c w ∈ coefficientLine ψ (f r)
    rw [← hv, eq]
    exact (s v).property)
  apply LinearEquiv.ofBijective l
  constructor
  · intro v w h
    exact Subtype.ext (coordinates_injective r et f (congrArg Subtype.val h))
  · intro w
    obtain ⟨v, hv⟩ := toLine_surjective r et ψ f w
    exact ⟨⟨N v, v, rfl⟩, Subtype.ext ((eq v).trans (congrArg Subtype.val hv))⟩

/-- The stalk of the sheaf on the small étale site, identified with
equivariant functions on the geometric roots. -/
def characterStalkLine :
    ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ) ≃ₗ[Λ] coefficientLine ψ (f r) :=
  (characterSheafStalk r et ψ Φ).toLinearEquiv.trans (normRangeLine r et ψ f compatible)

/-- Any geometric point of the finite cover trivializes the genuine
character-sheaf stalk over its coefficient ring. -/
def characterStalkEvaluation (x : Fibre k (f r)) :
    ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ) ≃ₗ[Λ] Λ :=
  (characterStalkLine r et ψ f compatible).trans (evaluate ψ x)

end DimensionGrowth.ArtinSchreierTwist
