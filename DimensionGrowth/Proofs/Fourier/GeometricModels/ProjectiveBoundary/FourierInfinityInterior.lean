/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityTranslations
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleSheaf

/-! The overlap with the original Artin–Schreier torsor of Katz–Laumon,
Theorem 2.4.1. Both coordinates are invertible on this overlap. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist
set_option autoImplicit false
set_option quotPrecheck false
variable {B : Type} [CommRing B] (q : ℕ) (hq : 2 ≤ q) (ξ y : Bˣ)
local notation "phase" => (((ξ⁻¹ * y : Bˣ) : B))

include hq

private theorem reciprocal_iff (u : Bˣ) :
    (ξ:B) * (1-(u:B)^(q-1)) = (u:B)^q * (y:B) ↔
    (↑(u⁻¹):B)^q - (↑(u⁻¹):B) = phase := by
  have power : (↑(u⁻¹):B) * (u:B)^q = (u:B)^(q-1) := by
    rw [show (u:B)^q = (u:B)*(u:B)^(q-1) by rw [← pow_succ']; congr 1; omega,
      ← mul_assoc, Units.inv_mul, one_mul]
  have one : (↑(u⁻¹):B)^q * (u:B)^q = 1 := by rw [← mul_pow, Units.inv_mul,one_pow]
  have rhs : (ξ:B)*phase = (y:B) := by rw [Units.val_mul,← mul_assoc,Units.mul_inv,one_mul]
  constructor
  · intro h
    apply ((ξ.isUnit.mul (u.isUnit.pow q)).mul_left_inj).mp
    calc
      _ = (ξ:B) * ((↑(u⁻¹):B)^q*(u:B)^q - (↑(u⁻¹):B)*(u:B)^q) := by ring
      _ = _ := by rw [one,power,h]; linear_combination -(u:B)^q * rhs
  · intro h
    calc
      _ = (ξ:B) * (((↑(u⁻¹):B)^q-(↑(u⁻¹):B))*(u:B)^q) := by rw [sub_mul,one,power]
      _ = _ := by rw [h,← mul_assoc,rhs,mul_comm]

private theorem reciprocalUnit (v : InfinityCoverPoint B q (ξ:B)) : IsUnit v.t := by
  have hu := ξ.isUnit.mul (infinityDenominator_unit hq v)
  rw [v.equation] at hu
  exact (isUnit_pow_iff (by omega : q ≠ 0)).mp (IsUnit.mul_iff.mp hu).1

private theorem phaseUnit (z : B) (h : z^q - z = phase) : IsUnit z := by
  apply isUnit_of_dvd_unit _ (ξ⁻¹ * y).isUnit
  exact h ▸ dvd_sub (dvd_pow_self z (by omega)) (dvd_refl z)

omit hq in
private theorem inv_twice {z : B} (h : IsUnit z) (g : IsUnit (↑(h.unit⁻¹) : B)) :
    (↑(g.unit⁻¹) : B) = z := by
  have eq : g.unit = h.unit⁻¹ := Units.ext g.unit_spec
  rw [eq,inv_inv,h.unit_spec]

/-- Inversion of the root identifies the fixed-frequency reciprocal points
with ordinary phase roots over every test algebra on the overlap. -/
def infinityInteriorRoots :
    {v : InfinityCoverPoint B q (ξ:B) // v.y = y} ≃ {z : B // z^q-z = phase} where
  toFun v :=
    let u := (reciprocalUnit q hq ξ v.val).unit
    ⟨↑(u⁻¹), (reciprocal_iff q hq ξ y u).1 (by simpa only [u, IsUnit.unit_spec, ← v.property] using v.val.equation)⟩
  invFun z :=
    let u := (phaseUnit q hq ξ y z.val z.property).unit
    ⟨⟨↑(u⁻¹), y, (reciprocal_iff q hq ξ y u⁻¹).2 (by simpa only [inv_inv, u, IsUnit.unit_spec] using z.property)⟩, rfl⟩
  left_inv v := by
    apply Subtype.ext
    apply InfinityCoverPoint.ext
    · exact inv_twice _ _
    · exact v.property.symm
  right_inv z := by
    apply Subtype.ext
    exact inv_twice _ _

/-- The affine translation formula expressed in the ordinary additive root. -/
theorem infinityInteriorRoot_mul (v : {v : InfinityCoverPoint B q (ξ:B) // v.y = y}) :
    (infinityInteriorRoots q hq ξ y v).val * v.val.t = 1 := by
  let h := reciprocalUnit q hq ξ v.val
  change (↑(h.unit⁻¹) : B) * v.val.t = _
  simpa only [h.unit_spec] using h.unit.inv_mul

omit hq in
/-- Inverting the compactified root conjugates the extended deck map to
addition of c on the original phase root. -/
theorem infinityInteriorRoots_translate (p e : ℕ) [Fact p.Prime] [CharP B p] (two : 2 ≤ p^e)
    (v : {v : InfinityCoverPoint B (p^e) (ξ:B) // v.y = y}) (c : B) (hc : c^(p^e) = c) :
    (infinityInteriorRoots (p^e) two ξ y ⟨infinityTranslate p e two v.val c hc, (infinityTranslate_y ..).trans v.property⟩).val =
      (infinityInteriorRoots (p^e) two ξ y v).val + c := by
  let v' : {v : InfinityCoverPoint B (p^e) (ξ:B) // v.y = y} := ⟨infinityTranslate p e two v.val c hc, (infinityTranslate_y ..).trans v.property⟩
  let z := (infinityInteriorRoots (p^e) two ξ y v).val
  let z' := (infinityInteriorRoots (p^e) two ξ y v').val
  have h := infinityInteriorRoot_mul (p^e) two ξ y v
  have h' := infinityInteriorRoot_mul (p^e) two ξ y v'
  have tr := infinityTranslate_spec p e two v.val c hc
  change z * v.val.t = 1 at h
  change z' * v'.val.t = 1 at h'
  change v'.val.t * (1+c*v.val.t) = v.val.t at tr
  change z' = z+c
  calc
    z' = z' * (z*v.val.t) := by rw [h,mul_one]
    _ = z * ((z'*v'.val.t)*(1+c*v.val.t)) := by
      calc
        _ = z * (z' * v.val.t) := by ring
        _ = _ := by rw [mul_assoc z' v'.val.t,tr]
    _ = z+c := by rw [h',one_mul]; linear_combination c * h

section Overlap
variable {A : Type} [CommRing A] [Algebra A B] (k : Type) [Field k] [Fintype k] (ξ₀ y₀ : Aˣ)
local notation "q₀" => Fintype.card k
local notation "ι" => algebraMap A B
local notation "ξ₁" => Units.map (ι).toMonoidHom ξ₀
local notation "y₁" => Units.map (ι).toMonoidHom y₀
local notation "r₀" => ((ξ₀⁻¹ * y₀ : Aˣ) : A)

omit hq in
/-- On the overlap, the finite compactified chart and the very same
Artin–Schreier cover used to define the Fourier phase represent the same
points over every test algebra of the affine base. -/
def infinityInteriorPoints :
    (AdjoinRoot (infinityFinitePolynomial (q₀) (ξ₀:A) y₀) →ₐ[A] B) ≃ PointsOver k (r₀) (ι) :=
  (infinityFinitePoints (q₀) (ξ₀:A) y₀).trans <|
    (infinityInteriorRoots (q₀) (Fintype.one_lt_card) (ξ₁) (y₁)).trans <|
      (Equiv.subtypeEquivRight (fun z => by simp only [Units.val_mul,map_mul,Units.coe_map_inv,Units.coe_map]; rfl)).trans
        (pointsEquiv k (r₀) (ι)).symm

local notation "T₀" => AdjoinRoot (infinityFinitePolynomial (q₀) (ξ₀:A) y₀)
local notation "t₀" => AdjoinRoot.root (infinityFinitePolynomial (q₀) (ξ₀:A) y₀)

omit hq in
theorem infinityInteriorPoints_mul (g : (T₀) →ₐ[A] B) :
    (infinityInteriorPoints k ξ₀ y₀ g).val (generator k (r₀)) * g (t₀) = 1 := by
  let v := infinityFinitePoints (q₀) (ξ₀:A) y₀ g
  let z := infinityInteriorRoots (q₀) Fintype.one_lt_card (ξ₁) (y₁) v
  have hz : (pointsEquiv k (r₀) (ι) (infinityInteriorPoints k ξ₀ y₀ g)).val = z.val := by
    let z' : {t : B // t^(q₀)-t = (ι) (r₀)} := ⟨z.val,by
      refine z.property.trans ?_
      simp only [Units.val_mul,map_mul,Units.coe_map_inv,Units.coe_map]; rfl⟩
    exact congrArg Subtype.val ((pointsEquiv k (r₀) (ι)).apply_symm_apply z')
  rw [pointsEquiv_generator] at hz
  rw [hz,← infinityFinitePoints_t (q₀) (ξ₀:A) y₀ g]
  exact infinityInteriorRoot_mul (q₀) Fintype.one_lt_card (ξ₁) (y₁) v

omit hq in
/-- The actual finite algebras on the overlap are isomorphic over A. The
two generators multiply to one under the comparison. -/
def infinityInteriorCoverIso : (T₀) ≃ₐ[A] Cover k (r₀) := by
  let pt := infinityInteriorPoints k ξ₀ y₀ (AlgHom.id A (T₀))
  let f : Cover k (r₀) →ₐ[A] (T₀) := { __ := pt.val, commutes' := DFunLike.congr_fun pt.property }
  let i : PointsOver k (r₀) (algebraMap A (Cover k (r₀))) := ⟨RingHom.id _,rfl⟩
  let g := (infinityInteriorPoints k ξ₀ y₀).symm i
  have h : f (generator k (r₀)) * (t₀) = 1 := infinityInteriorPoints_mul k ξ₀ y₀ _
  have j := infinityInteriorPoints_mul k ξ₀ y₀ g
  rw [show infinityInteriorPoints k ξ₀ y₀ g = i from Equiv.apply_symm_apply ..] at j
  change generator k (r₀) * g (t₀) = 1 at j
  apply AlgEquiv.ofAlgHom g f
  · apply AdjoinRoot.algHom_ext
    change g (f (generator k (r₀))) = generator k (r₀)
    have map := congrArg g h
    rw [map_mul,map_one] at map
    calc
      _ = g (f (generator k (r₀))) * (generator k (r₀) * g (t₀)) := by rw [j,mul_one]
      _ = generator k (r₀) * (g (f (generator k (r₀))) * g (t₀)) := by ring
      _ = _ := by rw [map,mul_one]
  · apply AdjoinRoot.algHom_ext
    change f (g (t₀)) = (t₀)
    have map := congrArg f j
    rw [map_mul,map_one] at map
    calc
      _ = f (g (t₀)) * (f (generator k (r₀)) * (t₀)) := by rw [h,mul_one]
      _ = (f (generator k (r₀)) * f (g (t₀))) * (t₀) := by ring
      _ = _ := by rw [map,one_mul]

omit hq in
theorem infinityInteriorCoverIso_root :
    generator k (r₀) * infinityInteriorCoverIso k ξ₀ y₀ (t₀) = 1 := by
  let i : PointsOver k (r₀) (algebraMap A (Cover k (r₀))) := ⟨RingHom.id _,rfl⟩
  have h := infinityInteriorPoints_mul k ξ₀ y₀ ((infinityInteriorPoints k ξ₀ y₀).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h

end Overlap
end DimensionGrowth.Fourier
