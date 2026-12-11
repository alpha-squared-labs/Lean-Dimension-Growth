/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilHilbert
public import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Descent from the geometric parameter line in Katz, Lemma 9.
Faithfully flat extension of coefficients contracts the extended
principal pencil ideal to itself. This descends flatness to the
original field. -/

@[expose] public noncomputable section
open Polynomial AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A Ω B : Type} [Field k] [CommRing A] [Algebra k A]
  [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing B] [Algebra Ω B]

private theorem polynomialMap_faithfullyFlat (h : A →+* B) (faithful : h.FaithfullyFlat) :
    (Polynomial.mapRingHom h).FaithfullyFlat := by
  let := h.toAlgebra
  let := Polynomial.algebra A B
  exact RingHom.FaithfullyFlat.isStableUnderBaseChange A B A[X] B[X] faithful

/-- The affine pencil is flat as soon as its members are regular after
a faithfully flat extension of the coordinates to the geometric field. -/
theorem parameterProjection_flat_of_geometric (h : A →+* B) (faithful : h.FaithfullyFlat)
    (over : h.comp (algebraMap k A) = (algebraMap Ω B).comp (algebraMap k Ω))
    (P : A[X]) (regular : ∀ t : Ω, (P.map h).eval (algebraMap Ω B t) ∈ nonZeroDivisors B) :
    (parameterProjection (k := k) P).Flat := by
  let I := Ideal.span {P}
  let J := Ideal.span {P.map h}
  let u := Polynomial.mapRingHom h
  have mapIdeal : I.map u = J := by simp [I,J,Ideal.map_span,u]
  have comap : J.comap u = I := by
    let := u.toAlgebra
    have : Module.FaithfullyFlat A[X] B[X] := polynomialMap_faithfullyFlat h faithful
    rw [←mapIdeal]
    exact Ideal.comap_map_eq_self_of_faithfullyFlat I
  let v := Ideal.quotientMap J u comap.ge
  have inj : Function.Injective v := Ideal.quotientMap_injective' comap.le
  let f := parameterProjection (k := k) P
  let g := parameterProjection (k := Ω) (P.map h)
  have gf : g.Flat := parameterProjection_flat _ regular
  let := f.toAlgebra
  apply Module.Flat.flat_iff_algebraMap_mem_nonZeroDivisors_of_isBezout.mpr
  intro r hr
  have nr : r.map (algebraMap k Ω) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k Ω).injective).mpr hr
  have reg := gf.map_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero nr)
  have square : v (f r) = g (r.map (algebraMap k Ω)) := by
    change Ideal.Quotient.mk J ((r.map (algebraMap k A)).map h) =
      Ideal.Quotient.mk J ((r.map (algebraMap k Ω)).map (algebraMap Ω B))
    rw [Polynomial.map_map,Polynomial.map_map,over]
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y hy
  apply inj
  rw [map_zero]
  apply reg.2
  rw [←square,←map_mul]
  exact (congrArg v hy).trans (map_zero v)

open Algebra.TensorProduct

/-- The faithfully flat extension in the preceding criterion can always
be taken to be the coordinate ring tensored with the algebraic closure. -/
theorem parameterProjection_flat_of_geometric_fibres (P : A[X])
    (regular : ∀ t : Ω, (P.map (includeRight : A →ₐ[k] Ω ⊗[k] A)).eval
      (algebraMap Ω (Ω ⊗[k] A) t) ∈ nonZeroDivisors _) :
    (parameterProjection (k := k) P).Flat := by
  let h := (includeRight : A →ₐ[k] Ω ⊗[k] A).toRingHom
  let e := (Algebra.TensorProduct.comm k A Ω).toRingEquiv.toRingHom
  have ff : (algebraMap A (A ⊗[k] Ω)).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have he : e.FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective (Algebra.TensorProduct.comm k A Ω).bijective
  have eq : e.comp (algebraMap A (A ⊗[k] Ω)) = h := RingHom.ext fun a ↦ Algebra.TensorProduct.comm_tmul k a 1
  apply parameterProjection_flat_of_geometric h (eq ▸ RingHom.FaithfullyFlat.stableUnderComposition _ _ ff he) _ P regular
  exact RingHom.ext fun a ↦ (includeRight : A →ₐ[k] Ω ⊗[k] A).commutes a

end DimensionGrowth.Katz
