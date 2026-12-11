/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules

/-! Deck translations of the compactified Artin–Schreier cover on the
nonzero-frequency chart in Katz–Laumon, Theorem 2.4.1, pp. 157–159. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (e : ℕ)
local notation "q" => p ^ e
variable (hq : 2 ≤ p^e) {ξ : A} (v : InfinityCoverPoint A (p^e) ξ) (c : A) (hc : c^(p^e) = c)

include p e hq hc

private theorem translate_identity :
    (1+c*v.t)^(q) - v.t^((q)-1)*(1+c*v.t) = 1-v.t^((q)-1) := by
  have powT : v.t^((q)-1) * v.t = v.t^(q) := by
    rw [← pow_succ]; congr 1; omega
  rw [add_pow_char_pow, one_pow, mul_pow, hc, mul_add, mul_one, mul_left_comm _ c, powT]
  ring

/-- Every additive deck translation is regular on this entire reciprocal
chart: its denominator divides the invertible element 1-t^(q-1). -/
theorem infinityTranslation_unit : IsUnit (1+c*v.t) := by
  apply isUnit_of_dvd_unit _ (infinityDenominator_unit hq v)
  rw [← translate_identity p e hq v c hc]
  exact dvd_sub (dvd_pow_self _ (by omega)) (dvd_mul_left ..)

private theorem translated_eq (u : Aˣ) (hu : (u:A) = 1+c*v.t) :
    ξ*(1-(v.t*↑(u⁻¹))^((q)-1)) = (v.t*↑(u⁻¹))^(q) * v.y := by
  apply (u.isUnit.pow (q)).mul_left_inj.mp
  have powU : (u:A)^(q) = (u:A)^((q)-1) * u := by
    rw [← pow_succ]; congr 1; omega
  have can (n : ℕ) : (↑(u⁻¹) : A)^n * (u:A)^n = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  have one : (↑(u⁻¹) : A)^((q)-1) * (u:A)^(q) = u := by rw [powU, ← mul_assoc, can, one_mul]
  calc
    _ = ξ*((u:A)^(q) - v.t^((q)-1)*(↑(u⁻¹)^((q)-1)*(u:A)^(q))) := by simp only [mul_pow]; ring
    _ = ξ*(1-v.t^((q)-1)) := by rw [one, hu, translate_identity p e hq v c hc]
    _ = _ := by rw [v.equation,mul_pow]; linear_combination -(v.t^(q)*(v.y:A)) * (can (q))

/-- The translation T ↦ T+c sends t=1/T to t/(1+c*t) and preserves both
the reciprocal base coordinate and the frequency. -/
def infinityTranslate : InfinityCoverPoint A (q) ξ :=
  let h := infinityTranslation_unit p e hq v c hc
  ⟨v.t * ↑(h.unit⁻¹), v.y, translated_eq p e hq v c hc h.unit h.unit_spec⟩

@[simp] theorem infinityTranslate_y : (infinityTranslate p e hq v c hc).y = v.y := by rfl

theorem infinityTranslate_spec :
    (infinityTranslate p e hq v c hc).t * (1+c*v.t) = v.t := by
  let h := infinityTranslation_unit p e hq v c hc
  change (v.t * ↑(h.unit⁻¹)) * (1+c*v.t) = _
  rw [mul_assoc, show ↑(h.unit⁻¹) * (1+c*v.t) = (1:A) by simpa only [h.unit_spec] using h.unit.inv_mul, mul_one]

omit hq hc in
/-- The special fibre of the finite cover is an étale-topological
equivalence over its base, with all nilpotents retained. -/
theorem infinityFiniteFibre_universalHomeomorphism (y : Aˣ) :
    UniversalHomeomorphism (Spec.algebraMap A (AdjoinRoot (infinityFinitePolynomial (q) 0 y))) := by
  rw [infinityFinitePolynomial_zero]
  have h := infinityRoot_universalHomeomorphism p e (0:A)
  rw [show (C (0:A) : A[X]) = 0 from map_zero _, sub_zero] at h
  exact h

omit hq hc in
theorem infinityFiniteFibre_etaleEquivalence (y : Aˣ) (Λ : Type) [Ring Λ] :
    (etaleModuleDirectImage.{0,0} Λ (Spec.algebraMap A (AdjoinRoot (infinityFinitePolynomial (q) 0 y)))).IsEquivalence := by
  have := infinityFiniteFibre_universalHomeomorphism p e y
  exact etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism Λ _


section FiniteDeck
variable (ξ : A) (y : Aˣ)
local notation "P₀" => infinityFinitePolynomial (p^e) ξ y
local notation "T" => AdjoinRoot (P₀)
local notation "r" => AdjoinRoot.root (P₀)
local notation "ι" => algebraMap A (T)

omit hc in
theorem infinityFiniteCharP : CharP (T) p := by
  have : Nontrivial A := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let b := infinityFiniteBasis (p^e) ξ y (by omega)
  have : Nonempty (Fin (p^e)) := ⟨⟨0,by omega⟩⟩
  have : Nontrivial (T) := b.repr.symm.injective.nontrivial
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    simpa only [map_natCast,map_zero] using congrArg (ι) (CharP.cast_eq_zero A p))

/-- Each translation induces an algebra endomorphism of the actual finite
cover over the base. -/
def infinityFiniteTranslation : (T) →ₐ[A] (T) := by
  letI := infinityFiniteCharP p e hq ξ y
  let pt := infinityFinitePoints (p^e) ξ y (AlgHom.id A (T))
  have same : ((ι) c)^(p^e) = (ι) c := by rw [← map_pow,hc]
  exact (infinityFinitePoints (p^e) ξ y).symm ⟨infinityTranslate p e hq pt.val ((ι) c) same, pt.property⟩

theorem infinityFiniteTranslation_root :
    infinityFiniteTranslation p e hq c hc ξ y (r) * (1 + (ι) c * (r)) = (r) := by
  let := infinityFiniteCharP p e hq ξ y
  let pt := infinityFinitePoints (p^e) ξ y (AlgHom.id A (T))
  have same : ((ι) c)^(p^e) = (ι) c := by rw [← map_pow,hc]
  simpa only [infinityFiniteTranslation, infinityFinitePoints_symm_root, pt, infinityFinitePoints_t,
    AlgHom.id_apply] using infinityTranslate_spec p e hq pt.val ((ι) c) same

/-- All translations fix every point above ξ=0 valued in a reduced test ring,
including the full geometric point as a morphism. -/
theorem infinityFiniteTranslation_fixed {B : Type} [CommRing B] [IsReduced B] (f : (T) →+* B)
    (boundary : f ((ι) ξ) = 0) :
    f.comp (infinityFiniteTranslation p e hq c hc ξ y).toRingHom = f := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    exact congrArg f ((infinityFiniteTranslation p e hq c hc ξ y).commutes a)
  · let pt := infinityFinitePoints (p^e) ξ y (AlgHom.id A (T))
    have eqn := congrArg f pt.val.equation
    have coord : pt.val.t = (r) := infinityFinitePoints_t ..
    rw [coord] at eqn
    change f ((ι) ξ * (1-(r)^((p^e)-1))) = f ((r)^(p^e) * (pt.val.y : T)) at eqn
    rw [map_mul, boundary, zero_mul, map_mul, map_pow] at eqn
    have hz : f (r) = 0 := isNilpotent_iff_eq_zero.mp ⟨p^e, ((pt.val.y.isUnit.map f).mul_left_inj.mp (by simpa using eqn.symm))⟩
    have eqt := congrArg f (infinityFiniteTranslation_root p e hq c hc ξ y)
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_one, hz,
      mul_zero, add_zero, mul_one] using eqt
private theorem translation_comp {b : A} (hb : b^(p^e) = b) (opp : b = -c) :
    (infinityFiniteTranslation p e hq c hc ξ y).comp (infinityFiniteTranslation p e hq b hb ξ y) =
      AlgHom.id A (T) := by
  let C := infinityFiniteTranslation p e hq c hc ξ y
  let D := infinityFiniteTranslation p e hq b hb ξ y
  have first := infinityFiniteTranslation_root p e hq c hc ξ y
  change C (r) * (1+(ι) c*(r)) = (r) at first
  have second := congrArg C (infinityFiniteTranslation_root p e hq b hb ξ y)
  change C (D (r) * (1+(ι) b*(r))) = C (r) at second
  rw [map_mul,map_add,map_one,map_mul,C.commutes,opp,map_neg] at second
  have cancel : (1+(-(ι) c)*C (r))*(1+(ι) c*(r)) = 1 := by
    linear_combination -(ι) c * first
  apply AdjoinRoot.algHom_ext
  change C (D (r)) = (r)
  calc
    _ = C (D (r)) * ((1+(-(ι) c)*C (r))*(1+(ι) c*(r))) := by rw [cancel,mul_one]
    _ = _ := by rw [← mul_assoc,second,first]

/-- A deck automorphism of the actual finite algebra, inverse to translation
by -c. These automorphisms need not be trivial on the nilpotents at infinity. -/
def infinityFiniteDeck : (T) ≃ₐ[A] (T) := by
  have hn : (-c)^(p^e) = -c := by
    simpa only [iterateFrobenius_def, hc] using (iterateFrobenius A p e).map_neg c
  exact AlgEquiv.ofAlgHom (infinityFiniteTranslation p e hq c hc ξ y) (infinityFiniteTranslation p e hq (-c) hn ξ y)
    (translation_comp p e hq c hc ξ y hn rfl) (translation_comp p e hq (-c) hn ξ y hc (neg_neg c).symm)

theorem infinityFiniteDeck_toAlgHom :
    (infinityFiniteDeck p e hq c hc ξ y).toAlgHom = infinityFiniteTranslation p e hq c hc ξ y := by rfl

end FiniteDeck

end DimensionGrowth.Fourier
