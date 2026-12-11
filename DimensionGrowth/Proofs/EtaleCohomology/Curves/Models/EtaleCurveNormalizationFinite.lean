/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Finiteness of the normalization of the affine line over a perfect
field, including finite inseparable extensions of its function field. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial
namespace DimensionGrowth.EtaleCompactSections

/-- A polynomial ring is a finite algebra over any source whose image
contains its constants and one positive power of the variable. -/
theorem polynomial_finite_of_range {R k : Type*} [CommRing R] [Field k] (f : R →+* k[X])
    (constants : ∀ c : k, C c ∈ f.range) {m : ℕ} (pos : 0 < m)
    (power : (X : k[X]) ^ m ∈ f.range) : f.Finite := by
  let := f.toAlgebra
  let A := Algebra.adjoin R ({(X : k[X])} : Set k[X])
  obtain ⟨r,hr⟩ := power
  have integral : IsIntegral R (X : k[X]) :=
    IsIntegral.of_pow pos (hr ▸ isIntegral_algebraMap (x := r))
  have mem (a : k[X]) : a ∈ A := by
    induction a using Polynomial.induction_on' with
    | add a b ha hb => exact A.add_mem ha hb
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      apply A.mul_mem _ (A.pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
      obtain ⟨d,hd⟩ := constants c
      exact hd ▸ A.algebraMap_mem d
  let : Module.Finite R A := Algebra.finite_adjoin_simple_of_isIntegral integral
  exact Module.Finite.of_surjective A.val.toLinearMap (fun x ↦ ⟨⟨x,mem x⟩,rfl⟩)

/-- A polynomial ring over a perfect field is finite over the image of
every iterate of Frobenius. -/
theorem polynomial_iterateFrobenius_finite (k : Type*) [Field k] (p : ℕ) [ExpChar k p]
    [PerfectRing k p] (n : ℕ) : (iterateFrobenius k[X] p n).Finite := by
  apply polynomial_finite_of_range _ _ (expChar_pow_pos k p n) ⟨X,rfl⟩
  intro c
  obtain ⟨d,hd⟩ := (iterateFrobeniusEquiv k p n).surjective c
  refine ⟨C d,?_⟩
  change (C d) ^ (p ^ n) = C c
  rw [← map_pow]
  exact congrArg C hd

/-- An injective comparison with a finite algebra makes an algebra finite
over a Noetherian base, allowing different structure maps on the target. -/
theorem ringHom_finite_of_injective_comp {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [IsNoetherianRing A] (f : A →+* B) (g : B →+* D) (inj : Function.Injective g)
    (finite : (g.comp f).Finite) : f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  let j : B →ₐ[A] D := { __ := g, commutes' := fun a ↦ rfl }
  let : Module.Finite A D := finite
  exact Module.Finite.of_injective j.toLinearMap inj

/-- The integral closure of k[X] in any finite extension of k(X) is finite
over k[X] when k is perfect. The finite purely inseparable part is handled
by a single Frobenius embedding into the separable normalization. -/
theorem finite_polynomial_normalization_of_perfect (k L : Type*) [Field k] [PerfectField k]
    [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L] :
    Module.Finite k[X] (integralClosure k[X] L) := by
  let E := separableClosure (RatFunc k) L
  let : Algebra k[X] E := ((algebraMap (RatFunc k) E).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  let : IsScalarTower k[X] (RatFunc k) E := .of_algebraMap_eq' rfl
  let : IsScalarTower k[X] E L := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) L, IsScalarTower.algebraMap_apply k[X] (RatFunc k) E]
    exact IsScalarTower.algebraMap_apply (RatFunc k) E L _
  let p := ringExpChar k
  let : ExpChar (RatFunc k) p := expChar_of_injective_algebraMap (algebraMap k (RatFunc k)).injective p
  let : ExpChar E p := expChar_of_injective_algebraMap (algebraMap (RatFunc k) E).injective p
  let : ExpChar L p := expChar_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
  let n := IsPurelyInseparable.exponent E L
  let Fr : L →+* E := (iterateFrobenius L p n).codRestrict E.toSubring fun a ↦ by
    obtain ⟨b,hb⟩ := IsPurelyInseparable.exponent_def' E p a
    change a ^ p ^ n ∈ E
    rw [← hb]
    exact b.property
  let S := integralClosure k[X] L
  let T := integralClosure k[X] E
  let H : S →+* T := (Fr.comp S.val.toRingHom).codRestrict T.toSubring fun a ↦ by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom k[X] E L) (algebraMap E L).injective).mp
    exact a.property.pow (p ^ n)
  have inj : Function.Injective H := fun x y h ↦ Subtype.ext (Fr.injective (congrArg Subtype.val h))
  have comp : H.comp (algebraMap k[X] S) = (algebraMap k[X] T).comp (iterateFrobenius k[X] p n) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    apply E.subtype.injective
    change (algebraMap k[X] L a) ^ (p ^ n) = algebraMap E L (algebraMap k[X] E (a ^ (p ^ n)))
    rw [← IsScalarTower.algebraMap_apply,map_pow]
  apply RingHom.finite_algebraMap.mp
  apply ringHom_finite_of_injective_comp (algebraMap k[X] S) H inj
  rw [comp]
  have fin : Module.Finite k[X] T := IsIntegralClosure.finite k[X] (RatFunc k) E T
  exact RingHom.Finite.comp ((RingHom.finite_algebraMap).mpr fin) (polynomial_iterateFrobenius_finite k p n)

end DimensionGrowth.EtaleCompactSections
