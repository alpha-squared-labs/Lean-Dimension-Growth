/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs

/-! Residue fields detect equality of sections of an unramified affine
scheme of finite type, over arbitrary, possibly nonreduced test rings. -/

public section
namespace DimensionGrowth.EllipticHalving

variable {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [Algebra.FiniteType R B] [Algebra.FormallyUnramified R B]

/-- The differences on a finite set of generators generate a nilpotent
ideal whenever the sections agree over all residue fields. Formal
unramifiedness then gives equality before reduction. -/
theorem unramifiedPoints_ext {x y : B →ₐ[R] C}
    (agree : ∀ p : PrimeSpectrum C,
      (IsScalarTower.toAlgHom R C p.asIdeal.ResidueField).comp x =
        (IsScalarTower.toAlgHom R C p.asIdeal.ResidueField).comp y) : x = y := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  let d (b : B) := x b - y b
  let I := Ideal.span (d '' (s : Set B))
  have fg : I.FG := Submodule.fg_span (s.finite_toSet.image d)
  have nil : IsNilpotent I := fg.isNilpotent_iff_le_nilradical.mpr (Ideal.span_le.mpr (by
    rintro _ ⟨b,_,rfl⟩
    apply mem_nilradical.mpr
    apply nilpotent_iff_mem_prime.mpr
    intro P hP
    apply Ideal.algebraMap_residueField_eq_zero.mp
    change algebraMap C P.ResidueField (x b - y b) = 0
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun (agree ⟨P,hP⟩) b))
  apply Algebra.FormallyUnramified.lift_unique I nil
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro b hb
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨b,hb,rfl⟩)

end DimensionGrowth.EllipticHalving
