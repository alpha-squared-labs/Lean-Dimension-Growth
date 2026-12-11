/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundarySmoothCharts
public import Mathlib.Algebra.MvPolynomial.Division
public import StacksFrontier.AlgebraicGeometry.Blowup.TwoGeneratorQuotient

/-! Scheme-theoretic closure of the torus part of a terminal boundary chart.
The kernel of restriction to the coordinate torus recovers the residual
equation after its common monomial factor has been removed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation

variable {R : Type} [CommRing R] [IsDomain R]

private theorem regularModEquation {A : Type} [CommRing A] [IsDomain A] (x f : A)
    (prime : Prime x) (nd : ¬ x ∣ f) :
    Ideal.Quotient.mk (Ideal.span {f}) x ∈ nonZeroDivisors (A ⧸ Ideal.span {f}) := by
  let π := Ideal.Quotient.mk (Ideal.span {f})
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z h
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  have eq : π (x*r) = 0 := (map_mul π _ _).trans h
  obtain ⟨s,es⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have dvd : x ∣ f*s := es ▸ dvd_mul_right x r
  obtain ⟨v,hv⟩ := (prime.dvd_or_dvd dvd).resolve_left nd
  have e : x*r = x*(f*v) := by rw [es,hv]; ring
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨v,mul_left_cancel₀ prime.ne_zero e⟩)

/-- Saturating a total-transform equation `x^k f` away from a prime
exceptional parameter `x` yields exactly the strict equation `f` when
`x` is not one of its factors. -/
theorem removeExceptionalPower {A : Type} [CommRing A] [IsDomain A] (x f : A) (k : ℕ)
    (prime : Prime x) (nd : ¬ x ∣ f) :
    let J := Ideal.span {x^k*f}
    let π := Ideal.Quotient.mk J
    let B := A ⧸ J
    RingHom.ker ((algebraMap B (Localization.Away (π x))).comp π) = Ideal.span {f} := by
  intro J π B
  ext t
  change algebraMap B (Localization.Away (π x)) (π t) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (π x))]
  constructor
  · rintro ⟨⟨s,⟨n,rfl⟩⟩,h⟩
    have vanish : π (x^n*t) = 0 := by simpa only [map_mul,map_pow] using h
    obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp vanish)
    let ρ := Ideal.Quotient.mk (Ideal.span {f})
    have eq' : ρ (x^n*t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨x^k*b,by rw [eq]; ring⟩)
    rw [map_mul,map_pow] at eq'
    have zero := mem_nonZeroDivisors_iff_left.mp ((nonZeroDivisors _).pow_mem (regularModEquation x f prime nd) n) (ρ t) eq'
    exact Ideal.Quotient.eq_zero_iff_mem.mp zero
  · intro ht
    obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp ht
    refine ⟨⟨(π x)^k,⟨k,rfl⟩⟩,?_⟩
    change (π x)^k*π t = 0
    rw [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b,by rw [eq]; ring⟩)

/-- For two coordinate boundary divisors, the same scheme-theoretic
saturation removes every exceptional monomial accumulated along the
entire sequence of blowups. -/
theorem removeBoundaryMonomial (f : Poly R 2) (r s : ℕ) (hx : ¬ X 0 ∣ f) (hy : ¬ X 1 ∣ f) :
    let m : Poly R 2 := X 0^r * X 1^s
    let J := Ideal.span {m*f}
    let π := Ideal.Quotient.mk J
    let B := Poly R 2 ⧸ J
    RingHom.ker ((algebraMap B (Localization.Away (π (X 0*X 1)))).comp π) = Ideal.span {f} := by
  intro m J π B
  let ρ := Ideal.Quotient.mk (Ideal.span {f})
  let a : Poly R 2 := X 0*X 1
  have reg : ρ a ∈ nonZeroDivisors _ := by
    rw [show ρ a = ρ (X 0)*ρ (X 1) from map_mul ρ _ _]
    exact (nonZeroDivisors _).mul_mem (regularModEquation _ f prime_X hx) (regularModEquation _ f prime_X hy)
  ext t
  change algebraMap B (Localization.Away (π a)) (π t) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (π a))]
  constructor
  · rintro ⟨⟨_,⟨n,rfl⟩⟩,h⟩
    have vanish : π (a^n*t) = 0 := by simpa only [map_mul,map_pow] using h
    obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp vanish)
    have vanish' : ρ (a^n*t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨m*b,by rw [eq]; ring⟩)
    rw [map_mul,map_pow] at vanish'
    exact Ideal.Quotient.eq_zero_iff_mem.mp (mem_nonZeroDivisors_iff_left.mp ((nonZeroDivisors _).pow_mem reg n) _ vanish')
  · rintro ht
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ht
    let n := max r s
    have dvd : m ∣ a^n := by
      rw [show a^n = (X 0 : Poly R 2)^n*(X 1)^n from mul_pow ..]
      exact mul_dvd_mul (pow_dvd_pow _ (le_max_left r s)) (pow_dvd_pow _ (le_max_right r s))
    obtain ⟨v,eq⟩ := dvd
    refine ⟨⟨(π a)^n,⟨n,rfl⟩⟩,?_⟩
    change (π a)^n*π (f*b) = 0
    rw [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨v*b,by rw [eq]; ring⟩)

/-- In a coordinate plane over a domain, a hypersurface whose equation is
divisible by neither coordinate is the scheme-theoretic closure of its
restriction to the coordinate torus. This also permits reducible hypersurfaces. -/
theorem boundaryChartClosure (f : Poly R 2) (hx : ¬ X 0 ∣ f) (hy : ¬ X 1 ∣ f) :
    let J := Ideal.span {f}
    let π := Ideal.Quotient.mk J
    let B := Poly R 2 ⧸ J
    RingHom.ker ((algebraMap B (Localization.Away (π (X 0 * X 1)))).comp π) = J := by
  intro J π B
  have reg : π (X 0 * X 1) ∈ nonZeroDivisors B := by
    rw [map_mul]
    exact Submonoid.mul_mem _ (regularModEquation _ f prime_X hx) (regularModEquation _ f prime_X hy)
  have inj : Function.Injective (algebraMap B (Localization.Away (π (X 0 * X 1)))) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 reg)
  ext t
  change algebraMap B _ (π t) = 0 ↔ t ∈ J
  rw [← (algebraMap B (Localization.Away (π (X 0 * X 1)))).map_zero,inj.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

omit [IsDomain R] in
private theorem not_coordinate_factor (i : Fin 2) {f : Poly R 2}
    (h : eval (0 : Vec R 2) f ≠ 0) : ¬ X i ∣ f := by
  rintro ⟨g,rfl⟩
  exact h (by simp)

/-- Exact closure ideal for every primitive unit chart of the modified
Artin–Schreier equation. -/
theorem primitiveBoundaryClosure (a b : ℕ) (cop : a.Coprime b) :
    let f : Poly R 2 := (X 0)^a*(X 1)^b-1
    let J := Ideal.span {f}
    let π := Ideal.Quotient.mk J
    let B := Poly R 2 ⧸ J
    RingHom.ker ((algebraMap B (Localization.Away (π (X 0 * X 1)))).comp π) = J := by
  intro f
  have h : eval (0 : Vec R 2) f ≠ 0 := by
    rw [(primitiveBoundaryAxes (R := R) a b cop).2.2]
    exact neg_ne_zero.mpr one_ne_zero
  exact boundaryChartClosure f (not_coordinate_factor 0 h) (not_coordinate_factor 1 h)

/-- The equation cuts out the scheme-theoretic image of the torus locus
inside the ambient affine chart, as a sheaf of ideals on that chart. -/
theorem boundaryChartImageIdeal (f : Poly R 2) (hx : ¬ X 0 ∣ f) (hy : ¬ X 1 ∣ f) :
    let J := Ideal.span {f}
    let π := Ideal.Quotient.mk J
    let B := Poly R 2 ⧸ J
    (Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away (π (X 0 * X 1)))).comp π))).ker =
      (Spec.map (CommRingCat.ofHom π)).ker := by
  intro J π B
  rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine, ker_appTop_Spec_map, ker_appTop_Spec_map]
  simp only [CommRingCat.hom_ofHom, Ideal.mk_ker, π, J]
  exact congrArg (fun I ↦ Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso (.of (Poly R 2))).inv.hom I))
    (boundaryChartClosure f hx hy)

/-- On a transverse chart over the polynomial coordinate `t`, neither
coordinate axis is a vertical component in either orientation of the
strict-transform equation. -/
theorem transverseBoundaryNoVerticalFactors (a b : ℕ) :
    let t : Polynomial R := Polynomial.X
    let M : Poly (Polynomial R) 2 := (X 0)^a*(X 1)^b
    ∀ i : Fin 2, (¬ X i ∣ C t - M) ∧ (¬ X i ∣ C t*M - 1) := by
  intro t M i
  have ne : (Polynomial.X : Polynomial R) ≠ 1 := by simpa using (Polynomial.X_ne_C (1 : R))
  constructor <;> apply not_coordinate_factor <;>
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [M,t,ha,hb,zero_pow,sub_ne_zero,ne]

end DimensionGrowth.WeilDeformation
