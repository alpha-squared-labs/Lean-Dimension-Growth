/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiPrincipalOpenClosure
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiNoetherianBounds
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! Uniform generators for the ideal of the closure of an affine
polynomial chart in every field fibre of a Noetherian family. -/
public noncomputable section
open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct nonZeroDivisors
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R]

/-- The ideal of the schematic closure of D(g) inside V(I),
pulled back to the original affine coordinates. -/
def principalSaturation (I : Ideal R) (g : R) : Ideal R :=
  let q := Ideal.Quotient.mk I
  (RingHom.ker (algebraMap (R ⧸ I) (Localization.Away (q g)))).comap q

theorem mem_principalSaturation (I : Ideal R) (g x : R) :
    x ∈ principalSaturation I g ↔ ∃ n : ℕ, g^n * x ∈ I := by
  rw [principalSaturation, Ideal.mem_comap, awayKernel_iff]
  simp only [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

/-- Closure is computed on the full prime spectrum, also when the
equations or the coefficient ring have nilpotents. -/
theorem closure_polynomialChart (I : Ideal R) (g : R) :
    closure (PrimeSpectrum.zeroLocus (I : Set R) ∩ (PrimeSpectrum.basicOpen g : Set _)) =
      PrimeSpectrum.zeroLocus (principalSaturation I g : Set R) := by
  let q := Ideal.Quotient.mk I
  let f := algebraMap (R ⧸ I) (Localization.Away (q g))
  have V : Set.range (PrimeSpectrum.comap q) = PrimeSpectrum.zeroLocus (I : Set R) := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have D : Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.comap q ⁻¹' PrimeSpectrum.basicOpen g :=
    PrimeSpectrum.localization_away_comap_range _ (q g)
  have range : Set.range (PrimeSpectrum.comap (f.comp q)) =
      PrimeSpectrum.zeroLocus (I : Set R) ∩ PrimeSpectrum.basicOpen g := by
    rw [PrimeSpectrum.comap_comp, Set.range_comp, D, Set.image_preimage_eq_range_inter, V]
  rw [← range, PrimeSpectrum.closure_range_comap]
  rfl

private theorem le_saturation (I : Ideal R) (g : R) : I ≤ principalSaturation I g :=
  fun x hx ↦ (mem_principalSaturation I g x).mpr ⟨0, by simpa using hx⟩

private theorem saturation_map_le {T : Type} [CommRing T] (I : Ideal R) (g : R) (f : R →+* T) :
    (principalSaturation I g).map f ≤ principalSaturation (I.map f) (f g) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  obtain ⟨m, hm⟩ := (mem_principalSaturation I g x).mp hx
  exact (mem_principalSaturation (I.map f) (f g) (f x)).mpr
    ⟨m, by simpa only [map_mul, map_pow] using Ideal.mem_map_of_mem f hm⟩

private theorem regular_mod_saturation (I : Ideal R) (g : R) :
    Ideal.Quotient.mk (principalSaturation I g) g ∈ (R ⧸ principalSaturation I g)⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    mem_principalSaturation, mem_principalSaturation]
  rintro ⟨n, h⟩
  exact ⟨n+1, by simpa only [pow_succ, mul_assoc] using h⟩

variable {A : Type} [CommRing A] {n : ℕ}
local notation "P" => MvPolynomial (Fin n) A

private def polyQuotientFibre (I : Ideal P) (k : Type) [Field k] [Algebra A k] :
    k ⊗[A] (P ⧸ I) ≃ₐ[k] MvPolynomial (Fin n) k ⧸ I.map (MvPolynomial.map (algebraMap A k)) := by
  let e := algebraTensorAlgEquiv (σ := Fin n) A k
  let u := includeRight (R := A) (A := k) (B := P)
  have comp : e.toRingHom.comp u.toRingHom = MvPolynomial.map (algebraMap A k) :=
    RingHom.ext fun p ↦ by
      change algebraTensorAlgEquiv A k (1 ⊗ₜ[A] p) = _
      rw [algebraTensorAlgEquiv_tmul, one_smul]
  refine (tensorQuotientEquiv (R := A) k P k I).trans (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map (MvPolynomial.map (algebraMap A k)) = (I.map u.toRingHom).map e.toRingHom
  rw [Ideal.map_map, comp]

private theorem polyQuotientFibre_class (I : Ideal P) (k : Type) [Field k] [Algebra A k] (g : P) :
    polyQuotientFibre I k (1 ⊗ₜ[A] Ideal.Quotient.mk I g) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap A k) g) := by
  change Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap A k))) (algebraTensorAlgEquiv A k (1 ⊗ₜ[A] g)) = _
  rw [algebraTensorAlgEquiv_tmul, one_smul]

/-- Saturating a polynomial ideal by one polynomial commutes with
field specialization over one nonempty parameter open. -/
theorem polynomialSaturation_generic [IsDomain A] (I : Ideal P) (g : P) :
    ∃ h : A, h ≠ 0 ∧ ∀ (k : Type) [Field k] (φ : A →+* k), φ h ≠ 0 →
      principalSaturation (I.map (MvPolynomial.map φ)) (MvPolynomial.map φ g) =
        (principalSaturation I g).map (MvPolynomial.map φ) := by
  let J := principalSaturation I g
  obtain ⟨h, hn, good⟩ := regular_in_fibres A _ (regular_mod_saturation I g)
  refine ⟨h, hn, fun k _ φ hh ↦ ?_⟩
  let := φ.toAlgebra
  let f := MvPolynomial.map (σ := Fin n) φ
  let q := Ideal.Quotient.mk (J.map f)
  let e := polyQuotientFibre J k
  have reg : q (f g) ∈ (MvPolynomial (Fin n) k ⧸ J.map f)⁰ := by
    rw [show q (f g) = e (1 ⊗ₜ[A] Ideal.Quotient.mk J g) from (polyQuotientFibre_class J k g).symm]
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    have hxy := e.injective (((e.map_mul _ _).trans hx).trans e.map_zero.symm)
    exact (congrArg e (mem_nonZeroDivisors_iff_left.mp (good k hh) y hxy)).trans e.map_zero
  apply le_antisymm
  · intro x hx
    obtain ⟨m, hm⟩ := (mem_principalSaturation _ _ _).mp hx
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_mono (f := f) (le_saturation I g) hm)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (mem_nonZeroDivisors_iff_left.mp (pow_mem reg m) _) (by simpa only [map_mul, map_pow] using hzero)
  · exact saturation_map_le I g f

/-- A single bound on the number and total degrees of the generators
of the saturation in every field fibre of a Noetherian family. -/
theorem polynomialSaturation_uniform [IsNoetherianRing A] (I : Ideal P) (g : P) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] (φ : A →+* k),
      ∃ T : Finset (MvPolynomial (Fin n) k), T.card ≤ b ∧ (∀ p ∈ T, p.totalDegree ≤ b) ∧
        Ideal.span (T : Set _) = principalSaturation (I.map (MvPolynomial.map φ)) (MvPolynomial.map φ g) := by
  classical
  apply uniformBound_of_generic
  · rintro k _ φ a b hab ⟨T, size, degree, eq⟩
    exact ⟨T, size.trans hab, fun p hp ↦ (degree p hp).trans hab, eq⟩
  · intro Z prime
    let : Z.IsPrime := prime
    let κ := Ideal.Quotient.mk Z
    let f := MvPolynomial.map (σ := Fin n) κ
    let J := I.map f
    obtain ⟨s, ns, good⟩ := polynomialSaturation_generic J (f g)
    obtain ⟨h, rfl⟩ := (Ideal.Quotient.mk_surjective (I := Z)) s
    obtain ⟨T, span⟩ := (principalSaturation J (f g)).fg_of_isNoetherianRing
    let d := T.card + T.sup (fun p ↦ p.totalDegree)
    refine ⟨h, fun inZ ↦ ns (Ideal.Quotient.eq_zero_iff_mem.mpr inZ), d, ?_⟩
    intro k _ φ zero nonzero
    let u := Ideal.Quotient.lift Z φ (fun _ hx ↦ zero hx)
    let v := MvPolynomial.map (σ := Fin n) u
    have comp : v.comp f = MvPolynomial.map φ := by
      apply RingHom.ext
      intro p
      exact (MvPolynomial.map_map ..).trans (congrArg (fun w ↦ MvPolynomial.map w p)
        (Ideal.Quotient.lift_comp_mk ..))
    refine ⟨T.image v, (Finset.card_image_le).trans (Nat.le_add_right ..), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hdeg : (v q).totalDegree ≤ q.totalDegree := Finset.sup_mono (support_map_subset u q)
      exact hdeg.trans ((Finset.le_sup (s := T) (f := fun r ↦ r.totalDegree) hq).trans (Nat.le_add_left ..))
    · have eq := good k u nonzero
      change principalSaturation ((I.map f).map v) (v (f g)) = _ at eq
      rw [Ideal.map_map, comp, ← RingHom.comp_apply, comp] at eq
      rw [eq, ← span, Ideal.map_span]
      simp [v]

end DimensionGrowth.BettiPhaseGraph
