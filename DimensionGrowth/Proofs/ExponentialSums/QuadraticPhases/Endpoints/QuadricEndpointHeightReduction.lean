/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointOrbitHeight
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointIntegralFactors

/-! A single integral exceptional orbit equation and clearing coefficient
with all bounds measured in the original fully effective cubic. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
namespace DimensionGrowth

/-- The original descended divisor, its marked factor rows and the common
pivot are chosen before the residue map. The norm of the pivot and the
coefficient widths of this same equation have a uniform power bound in
the number-field height of the cubic. -/
theorem quadricEndpoint_heightControlledReduction (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ {F : Poly K n}, F.IsHomogeneous 3 → F ≠ 0 →
      effective F = n → singularCodim F 3 → quadricSpan F →
    ∀ {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)},
      normalFlag (geometric F) A S (baseSpace H) 4 → finrank (Alg K) S + 3 = n →
      finrank (Alg K) A = 3 → ∀ J : Submodule (Alg K) (Vec (Alg K) n),
      finrank (Alg K) J + 1 = n → J ≠ baseSpace H →
      (∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) →
      let T := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
      let W := C * coeffHeight F ^ E
      ∃ (Q : Poly (𝓞 K) n) (b : 𝓞 K) (h : Fin T.ncard → Vec (𝓞 (Alg K)) n)
        (e : Fin T.ncard ≃ T) (i : Fin n),
        Q.IsHomogeneous T.ncard ∧ Q.totalDegree = T.ncard ∧ 1 ≤ T.ncard ∧ T.ncard ≤ 2 ∧
        b ≠ 0 ∧ ((Ideal.span {b}).absNorm : ℝ) ≤ W ∧
        (∀ p : Ideal (𝓞 K), W < p.absNorm → b ∉ p) ∧
        coeffHeight (map (algebraMap (𝓞 K) K) Q) ≤ W ∧
        largeCoefficients (map (algebraMap (𝓞 K) K) Q) W ∧
        (∀ a, h a i = algebraMap (𝓞 K) (𝓞 (Alg K)) b) ∧
        (∀ a x, x ∈ (e a).val ↔ (fun t ↦ (h a t : Alg K)) ⬝ᵥ x = 0) ∧
        quadricEndpointOpen (geometric F) A (baseSpace H) 4 =
          {x | x ∉ baseSpace H ∧ eval x (geometric (map (algebraMap (𝓞 K) K) Q)) ≠ 0} ∧
        ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), ∃ ρ : 𝓞 (Alg K) →+* Alg k,
          ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ ∧
          (φ b ≠ 0 → ∀ x : Vec (Alg k) n,
            eval x (geometric (map φ Q)) ≠ 0 ↔ ∀ a, (fun t ↦ ρ (h a t)) ⬝ᵥ x ≠ 0) := by
  obtain ⟨c,one,orbit⟩ := quadricEndpoint_integralOrbitEquation K
  obtain ⟨B,E,bp,ep,height⟩ := quadricEndpointOrbit_height K n
  refine ⟨c*B,E,mul_pos (zero_lt_one.trans_le one) bp,ep,?_⟩
  intro F hom nz full cod quad A S H flag width rad J jdim off factor T W
  obtain ⟨pos,two,D,Q,u,w,e,i,pivot,kernel,eq,hq,deg,model,size,mask⟩ :=
    orbit hom full flag width rad J jdim off factor
  have estimate := height hom nz full cod quad flag width rad J factor two D w e i pivot kernel eq
  have dn : 0 ≤ coeffHeight D := (Height.mulHeight_pos _).le
  have cn : 0 ≤ c := zero_le_one.trans one
  have cap : c * coeffHeight D ≤ W := (mul_le_mul_of_nonneg_left estimate cn).trans_eq (mul_assoc ..).symm
  obtain ⟨b,h,nb,bnorm,entries,zeros,residue⟩ := quadricEndpoint_clearOrbitEquation Q hq pos D w i pivot
    u model eq _ (mul_nonneg cn dn) size
  have norm : ((Ideal.span {b}).absNorm : ℝ) ≤ W := bnorm.trans cap
  refine ⟨Q,b,h,e,i,hq,deg,pos,two,nb,norm,?_,?_,?_,entries,fun a x ↦ (kernel a x).trans (zeros a x),mask,residue⟩
  · intro p large hb
    have pn : 0 < (Ideal.span {b}).absNorm := Nat.pos_of_ne_zero (fun z ↦ nb
      (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp z)))
    have divides := Ideal.absNorm_dvd_absNorm_of_le (p.span_singleton_le_iff_mem.mpr hb)
    exact large.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd pn divides)).trans norm)
  · rw [model,show coeffHeight ((u : K) • D) = coeffHeight D from Finsupp.mulHeight_smul D.coeff u.ne_zero]
    exact (le_mul_of_one_le_left dn one).trans cap
  · rw [model]
    intro a ha
    exact ⟨(size a ha).1,fun v ↦ ((size a ha).2 v).trans cap⟩

end DimensionGrowth
