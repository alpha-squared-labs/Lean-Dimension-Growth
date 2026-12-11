/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCurveProductFormula
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricFunctionField
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order

/-! A nonconstant rational function determines a finite function field
extension in the coordinate t = a/(a-1). Its zeros and poles are the
positive parts of the divisors of t and t-1 on the same affine chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {F : Type*} [Field F]

/-- This involutive change sends zero to zero and infinity to one. -/
def curveDivisorParameter (a : F) := a / (a - 1)

theorem curveDivisorParameter_sub_one {a : F} (h : a ≠ 1) :
    curveDivisorParameter a - 1 = (a - 1)⁻¹ := by
  unfold curveDivisorParameter
  field_simp [sub_ne_zero.mpr h]
  ring

theorem curveDivisorParameter_involutive {a : F} (h : a ≠ 1) :
    curveDivisorParameter (curveDivisorParameter a) = a := by
  change a / (a - 1) / (curveDivisorParameter a - 1) = a
  rw [curveDivisorParameter_sub_one h, div_inv_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C] (f : C ⟶ Spec (.of k))
  [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)

include f dim in
/-- The finite extension can use the prescribed rational function as parameter. -/
theorem geometricCurve_finite_over_parameter (t : C.functionField) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    Transcendental k t → FiniteDimensional (IntermediateField.adjoin k {t}) C.functionField := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  intro ht
  obtain ⟨u,over,fin⟩ := EtaleField.geometricFunctionField_finite_parameter f dim
  let := u.toAlgebra
  have : FiniteDimensional (RatFunc k) C.functionField := fin
  have : IsScalarTower k (RatFunc k) C.functionField := IsScalarTower.of_algebraMap_eq' over.symm
  exact FunctionField.finiteDimensional_of_adjoin_transcendental ht

include dim in
/-- The rational-function-field embedding determined by t evaluates X at t
and induces a finite (possibly inseparable) extension. -/
theorem geometricCurve_rationalParameterMap (t : C.functionField) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    Transcendental k t → ∃ g : RatFunc k →ₐ[k] C.functionField,
      g RatFunc.X = t ∧ (letI := g.toRingHom.toAlgebra; FiniteDimensional (RatFunc k) C.functionField) := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  intro ht
  let L := IntermediateField.adjoin k {t}
  let e := RatFunc.algEquivOfTranscendental t ht
  let g := (IntermediateField.val L).comp e.toAlgHom
  refine ⟨g, ?_, ?_⟩
  · exact RatFunc.algEquivOfTranscendental_X t ht
  · let := g.toRingHom.toAlgebra
    let := e.toRingHom.toAlgebra
    have : IsScalarTower (RatFunc k) L C.functionField := IsScalarTower.of_algebraMap_eq' rfl
    have : Module.Finite (RatFunc k) L := RingHom.Finite.of_surjective e.toRingHom e.surjective
    have : Module.Finite L C.functionField := geometricCurve_finite_over_parameter f dim t ht
    exact Module.Finite.trans L C.functionField

/-- Over an algebraically closed field the transformed parameter is
transcendental as soon as the original function is nonconstant. -/
theorem curveDivisorParameter_transcendental [IsAlgClosed k] [Algebra k F] {a : F}
    (nc : a ∉ Set.range (algebraMap k F)) : Transcendental k (curveDivisorParameter a) := by
  intro halg
  let L := algebraicClosure k F
  have bot : L = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
  have ht : curveDivisorParameter a ∈ L := mem_algebraicClosure_iff.mpr halg
  have ha : a ≠ 1 := fun h ↦ nc ⟨1, (map_one _).trans h.symm⟩
  apply nc
  apply IntermediateField.mem_bot.mp
  rw [← bot, ← curveDivisorParameter_involutive ha]
  exact L.div_mem ht (L.sub_mem ht L.one_mem)

variable [IsLocallyNoetherian C]

/-- Common poles of t and t-1 cancel, while their zero fibres are disjoint.
The positive parts alone recover the signed order of the original equation. -/
theorem curveDivisorParameter_order (x : C) [IsDiscreteValuationRing (C.presheaf.stalk x)]
    {a : C.functionField} (nz : a ≠ 0) (one : a ≠ 1) :
    C.ord a x = max (C.ord (curveDivisorParameter a) x) 0 -
      max (C.ord (curveDivisorParameter a - 1) x) 0 := by
  let t := curveDivisorParameter a
  let s := t - 1
  have tn : t ≠ 0 := div_ne_zero nz (sub_ne_zero.mpr one)
  have sn : s ≠ 0 := by
    dsimp only [s,t]
    rw [curveDivisorParameter_sub_one one]
    exact inv_ne_zero (sub_ne_zero.mpr one)
  have ts : t + -s = 1 := by dsimp [s]; ring
  have st : s + 1 = t := sub_add_cancel _ _
  have A := Scheme.ord_add (X := C) (x := x) (f := t) (g := -s) (ts ▸ one_ne_zero)
  have B := Scheme.ord_add (X := C) (x := x) (f := s) (g := 1) (st ▸ tn)
  have D := Scheme.ord_add (X := C) (x := x) (f := t) (g := -1) (show t + -1 ≠ 0 by simpa only [s, sub_eq_add_neg] using sn)
  rw [ts, C.ord_neg, C.ord_one] at A
  rw [st, C.ord_one] at B
  rw [C.ord_neg, C.ord_one, ← sub_eq_add_neg] at D
  change min (C.ord t x) 0 ≤ C.ord s x at D
  change C.ord a x = max (C.ord t x) 0 - max (C.ord s x) 0
  have eq : t / s = a := curveDivisorParameter_involutive one
  nth_rw 1 [← eq]
  rw [C.ord_div x tn sn]
  change min (C.ord t x) (C.ord s x) ≤ 0 at A
  change min (C.ord s x) 0 ≤ C.ord t x at B
  omega

section Divisor
variable [IsNoetherian C]
omit [IsLocallyNoetherian C] [LocallyOfFiniteType f] in
/-- A constant rational unit has ordinary divisor zero. -/
theorem ordinaryClosedPrincipalDivisor_constant (a : Additive C.functionFieldˣ)
    (constant : a.toMul.val ∈ Set.range (EtaleField.functionFieldConstants f)) :
    ordinaryClosedPrincipalDivisor C dim a = 0 := by
  obtain ⟨c,hc⟩ := constant
  have nz : c ≠ 0 := fun eq ↦ a.toMul.ne_zero (hc.symm.trans (eq ▸ map_zero _))
  let s := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop
  have unit := (isUnit_iff_ne_zero.mpr nz).map s.hom
  apply WeilDivisor.ext
  intro x
  rw [ordinaryClosedPrincipalDivisor_coeff, ← hc]
  exact C.ord_of_isUnit unit (show x.val ∈ (⊤ : C.Opens) from trivial)

omit [IsLocallyNoetherian C] in
/-- The principal cycle is the difference of the effective fibres over zero
and one in the transformed coordinate. -/
theorem ordinaryClosedPrincipalDivisor_eq_fibreDifference
    (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))
    (a : Additive C.functionFieldˣ) (one : a.toMul.val ≠ 1) :
    let t := curveDivisorParameter a.toMul.val
    let u := Units.mk0 t (div_ne_zero a.toMul.ne_zero (sub_ne_zero.mpr one))
    let v := Units.mk0 (t-1) (by
      rw [show t - 1 = (a.toMul.val - 1)⁻¹ from curveDivisorParameter_sub_one one]
      exact inv_ne_zero (sub_ne_zero.mpr one))
    ordinaryClosedPrincipalDivisor C dim a =
      (ordinaryClosedPrincipalDivisor C dim (Additive.ofMul u))⁺ -
        (ordinaryClosedPrincipalDivisor C dim (Additive.ofMul v))⁺ := by
  intro t u v
  apply WeilDivisor.ext
  intro x
  have := regular x
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_posPart, WeilDivisor.coeff_posPart,
    ordinaryClosedPrincipalDivisor_coeff, ordinaryClosedPrincipalDivisor_coeff, ordinaryClosedPrincipalDivisor_coeff]
  exact curveDivisorParameter_order x.val a.toMul.ne_zero one
end Divisor

end DimensionGrowth.EtaleCompactSections
