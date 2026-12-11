/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-! The residue parameter of a trace-dual frequency in the Poisson formula. -/

public noncomputable section
open NumberField
open scoped nonZeroDivisors

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- Fractional ideal dual to Q under the absolute trace pairing. -/
abbrev dualIdeal (Q : Ideal (𝓞 K)) :=
  FractionalIdeal.dual ℤ ℚ (Q : FractionalIdeal (𝓞 K)⁰ K)

private def traceModZ (ξ : K) : 𝓞 K →+ AddCircle (1:ℚ) :=
  AddMonoidHom.mk' (fun x ↦ ((Algebra.trace ℚ K (ξ*(x:K)):ℚ) : AddCircle (1:ℚ)))
    (fun x y ↦ by simp [mul_add])

private theorem traceModZ_zero_iff (ξ : K) (x : 𝓞 K) :
    traceModZ ξ x = 0 ↔ Algebra.trace ℚ K (ξ*(x:K)) ∈ (algebraMap ℤ ℚ).range := by
  change ((_ : ℚ) : AddCircle (1:ℚ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul, RingHom.mem_range]

/-- The additive character of the residue ring associated to a trace-dual
element. The trace is reduced in ℚ/ℤ before applying the complex exponential. -/
def residueTraceCharacter (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (ξ : K) (hξ : ξ ∈ dualIdeal Q) :
    AddChar (𝓞 K ⧸ Q) ℂ :=
  TauCeti.expCircle.compAddMonoidHom (QuotientAddGroup.lift Q.toAddSubgroup (traceModZ ξ) (by
    intro x hx
    exact (traceModZ_zero_iff ξ x).mpr
      ((FractionalIdeal.mem_dual (FractionalIdeal.coeIdeal_ne_zero.mpr hQ)).mp hξ (x:K)
        (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hx))))

theorem residueTraceCharacter_apply (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (ξ : K)
    (hξ : ξ ∈ dualIdeal Q) (x : 𝓞 K) :
    residueTraceCharacter Q hQ ξ hξ (Ideal.Quotient.mk Q x) =
      TauCeti.expCircle ((Algebra.trace ℚ K (ξ*(x:K)):ℚ) : AddCircle (1:ℚ)) := by
  unfold residueTraceCharacter traceModZ
  rfl

/-- A fixed primitive finite character identifies this character with the
original scalar frequency used by the finite Fourier transform. -/
def traceFrequency (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive) (ξ : K) (hξ : ξ ∈ dualIdeal Q) :
    𝓞 K ⧸ Q := by
  let := Ring.HasFiniteQuotients.finiteQuotient hQ
  exact hψ.mulShiftAddEquiv.symm (residueTraceCharacter Q hQ ξ hξ)

theorem traceFrequency_phase (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive) (ξ : K) (hξ : ξ ∈ dualIdeal Q) (x : 𝓞 K) :
    ψ (traceFrequency Q hQ ψ hψ ξ hξ * Ideal.Quotient.mk Q x) =
      TauCeti.expCircle ((Algebra.trace ℚ K (ξ*(x:K)):ℚ) : AddCircle (1:ℚ)) := by
  let := Ring.HasFiniteQuotients.finiteQuotient hQ
  exact congrArg (fun χ : AddChar (𝓞 K ⧸ Q) ℂ ↦ χ (Ideal.Quotient.mk Q x))
    (hψ.mulShift_mulShiftAddEquiv_symm (residueTraceCharacter Q hQ ξ hξ))

/-- Two lifts determine the same finite Fourier parameter exactly when their
difference belongs to the trace dual of the integers (the inverse different). -/
theorem traceFrequency_eq_iff (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive) (ξ η : K)
    (hξ : ξ ∈ dualIdeal Q) (hη : η ∈ dualIdeal Q) :
    traceFrequency Q hQ ψ hψ ξ hξ = traceFrequency Q hQ ψ hψ η hη ↔
      ξ-η ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  let := Ring.HasFiniteQuotients.finiteQuotient hQ
  rw [traceFrequency, traceFrequency, hψ.mulShiftAddEquiv.symm.injective.eq_iff,
    FractionalIdeal.mem_dual one_ne_zero]
  have he (x : 𝓞 K) : residueTraceCharacter Q hQ ξ hξ (Ideal.Quotient.mk Q x) =
      residueTraceCharacter Q hQ η hη (Ideal.Quotient.mk Q x) ↔
      Algebra.trace ℚ K ((ξ-η)*(x:K)) ∈ (algebraMap ℤ ℚ).range := by
    rw [residueTraceCharacter_apply, residueTraceCharacter_apply, TauCeti.expCircle_injective.eq_iff,
      ← sub_eq_zero, ← AddCircle.coe_sub, ← map_sub, ← sub_mul]
    exact traceModZ_zero_iff (ξ-η) x
  constructor
  · intro h z hz
    obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hz
    exact (he x).mp (h ▸ rfl)
  · intro h
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (he x).mpr (h (x:K) ((FractionalIdeal.mem_one_iff _).mpr ⟨x, rfl⟩))

/-- Every residue parameter occurs at a nonzero prime ideal, even if the
ideal is nonprincipal. Strict containment of the two trace-dual ideals gives
a nonzero parameter; scaling its lift by an integer gives any parameter. -/
theorem traceFrequency_surjective (Q : Ideal (𝓞 K)) [Q.IsMaximal] (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ.IsPrimitive) (l : 𝓞 K ⧸ Q) :
    ∃ (ξ : K) (hξ : ξ ∈ dualIdeal Q), traceFrequency Q hQ ψ hψ ξ hξ = l := by
  let := Ideal.Quotient.field Q
  let := Ring.HasFiniteQuotients.finiteQuotient hQ
  let D := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
  have hQ' : (Q : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hQ
  have hD : D ≤ dualIdeal Q := by
    intro x hx
    exact (FractionalIdeal.mem_dual hQ').mpr fun z hz ↦
      (FractionalIdeal.mem_dual one_ne_zero).mp hx z (FractionalIdeal.coeIdeal_le_one hz)
  have hstrict : ¬ dualIdeal Q ≤ D := by
    intro h
    have he : D * (Q : FractionalIdeal (𝓞 K)⁰ K)⁻¹ = D * 1 :=
      (FractionalIdeal.dual_eq_mul_inv ℤ ℚ _).symm.trans ((le_antisymm h hD).trans (mul_one D).symm)
    have h1 := mul_left_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero) he
    exact Ideal.IsMaximal.ne_top ‹Q.IsMaximal› (by simpa [Ideal.one_eq_top] using h1)
  obtain ⟨t, ht, htD⟩ := Set.not_subset.mp hstrict
  let a := traceFrequency Q hQ ψ hψ t ht
  have hz : traceFrequency Q hQ ψ hψ 0 (Submodule.zero_mem _) = 0 := by
    apply hψ.mulShiftAddEquiv.injective
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [AddChar.IsPrimitive.mulShiftAddEquiv_apply, AddChar.mulShift_apply, zero_mul,
      AddChar.map_zero_eq_one]
    simpa only [zero_mul, map_zero, QuotientAddGroup.mk_zero, AddChar.map_zero_eq_one] using
      traceFrequency_phase Q hQ ψ hψ 0 (Submodule.zero_mem _) x
  have ha : a ≠ 0 := by
    intro ha
    have h := (traceFrequency_eq_iff Q hQ ψ hψ t 0 ht (Submodule.zero_mem _)).mp (ha.trans hz.symm)
    exact htD (by simpa using h)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (l/a)
  have hbt : (b:K)*t ∈ dualIdeal Q := (dualIdeal Q).coeToSubmodule.smul_mem b ht
  refine ⟨(b:K)*t, hbt, ?_⟩
  apply hψ.mulShiftAddEquiv.injective
  ext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [AddChar.IsPrimitive.mulShiftAddEquiv_apply, AddChar.mulShift_apply]
  rw [traceFrequency_phase]
  have h := traceFrequency_phase Q hQ ψ hψ t ht (b*x)
  rw [map_mul (Ideal.Quotient.mk Q), ← mul_assoc, show traceFrequency Q hQ ψ hψ t ht * Ideal.Quotient.mk Q b = l by
    change a * Ideal.Quotient.mk Q b = l
    rw [hb, mul_comm, div_mul_cancel₀ _ ha]] at h
  rw [show (b:K)*t*(x:K) = t*((b*x:𝓞 K):K) by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    ring]
  exact h.symm

/-- The absolute trace pairing in the integral coordinates of x. -/
theorem trace_mul_eq_sum_basis {r : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K)) (ξ : K) (x : 𝓞 K) :
    Algebra.trace ℚ K (ξ*(x:K)) = ∑ j, (b.equivFun x j:ℚ)*Algebra.trace ℚ K (ξ*(b j:K)) := by
  let T : 𝓞 K →+ ℚ := AddMonoidHom.mk' (fun z ↦ Algebra.trace ℚ K (ξ*(z:K)))
    (fun z w ↦ by simp [mul_add])
  calc
    _ = T (∑ j, b.equivFun x j • b j) := (congrArg T (b.sum_equivFun x)).symm
    _ = _ := by rw [map_sum]; simp_rw [map_zsmul T, zsmul_eq_mul]; rfl

/-- Trace coordinates identify the translates of the inverse different with
translates of ℤʳ. This also specifies the actual Fourier indices in a fixed
integral basis, including at the complex places of K. -/
theorem traceCoset_coordinates {r : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K)) (τ : K) :
    ∃ e : (Fin r → ℤ) ≃ {z : K // z-τ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)},
      ∀ m j, Algebra.trace ℚ K ((e m : K)*(b j:K)) = m j + Algebra.trace ℚ K (τ*(b j:K)) := by
  classical
  let D := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
  let c := (b.localizationLocalization ℚ (nonZeroDivisors ℤ) K).traceDual.equivFun
  have hc (z : K) (j : Fin r) : c z j = Algebra.trace ℚ K (z*(b j:K)) := by
    simp [c, Algebra.traceForm_apply, Module.Basis.localizationLocalization_apply]
  have hD (z : K) : z ∈ D ↔ ∀ j, ∃ m : ℤ, (m:ℚ) = c z j := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h j
      rw [hc]
      exact h (b j:K) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
    · intro h x hx
      obtain ⟨u, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hx
      rw [Algebra.traceForm_apply, trace_mul_eq_sum_basis b z u]
      refine Subring.sum_mem _ fun j _ ↦ Subring.mul_mem _ ⟨_, rfl⟩ ?_
      exact hc z j ▸ h j
  let f (m : Fin r → ℤ) : {z : K // z-τ ∈ D} := ⟨τ + c.symm (fun i ↦ (m i:ℚ)), by
    rw [add_sub_cancel_left, hD, c.apply_symm_apply]
    exact fun j ↦ ⟨m j, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro m m' h
    have hh : (fun j ↦ (m j:ℚ)) = (fun j ↦ (m' j:ℚ)) :=
      c.symm.injective (add_left_cancel (congrArg Subtype.val h))
    exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun hh i)
  have hsur : Function.Surjective f := by
    intro z
    choose m hm using (hD _).mp z.property
    have hh : c.symm (fun j ↦ (m j:ℚ)) = z.val-τ := c.symm_apply_eq.mpr (funext hm)
    exact ⟨m, Subtype.ext (by change τ+c.symm _ = z.val; rw [hh, add_sub_cancel])⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, ?_⟩
  intro m j
  rw [← hc, ← hc]
  change c (τ+c.symm (fun i ↦ (m i:ℚ))) j = _
  simp only [map_add, c.apply_symm_apply, Pi.add_apply, add_comm]

/-- A box in the real trace coordinates of the Poisson formula lies in a
Minkowski box enlarged by one constant for the fixed field and basis. -/
theorem archimedeanWidth_of_traceCoordinates {r : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : K) (T : ℝ), 0 ≤ T →
      (∀ j, (|(Algebra.trace ℚ K (z*(b j:K)))|:ℚ) ≤ T) → ∀ v : InfinitePlace K, v z ≤ C*T := by
  classical
  let c := (b.localizationLocalization ℚ (nonZeroDivisors ℤ) K).traceDual
  let M (v : InfinitePlace K) := ∑ j, v (c j)
  have hm (v) : 0 ≤ M v := Finset.sum_nonneg fun _ _ ↦ apply_nonneg ..
  refine ⟨1+∑ v, M v, by linarith [Finset.sum_nonneg (s := Finset.univ) (fun v _ ↦ hm v)], ?_⟩
  intro z T hT ht v
  have hq (a : ℚ) : v (a:K) = (|a|:ℚ) := by
    rw [← v.mk_embedding, InfinitePlace.apply, map_ratCast, Rat.cast_abs,
      ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_ratCast]
  have hc (j) : c.equivFun z j = Algebra.trace ℚ K (z*(b j:K)) := by
    simp [c, Algebra.traceForm_apply, Module.Basis.localizationLocalization_apply]
  calc
    v z = v (∑ j, c.equivFun z j • c j) := congrArg v (c.sum_equivFun z).symm
    _ ≤ ∑ j, v (c.equivFun z j • c j) := v.val.sum_le _ _
    _ ≤ ∑ j, T * v (c j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Algebra.smul_def, eq_ratCast, map_mul, hq, hc]
      exact mul_le_mul_of_nonneg_right (ht j) (apply_nonneg ..)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm T]
      apply mul_le_mul_of_nonneg_right _ hT
      have h := Finset.single_le_sum (fun v _ ↦ hm v) (Finset.mem_univ v)
      change M v ≤ _
      linarith

end DimensionGrowth
