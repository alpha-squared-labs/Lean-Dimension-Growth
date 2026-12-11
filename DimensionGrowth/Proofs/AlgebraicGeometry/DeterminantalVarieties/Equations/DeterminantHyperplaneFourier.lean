/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier

/-! Restriction to an actual residue-field hyperplane in `Claim.determinantCosets`.
The transpose maps its ambient frequencies onto the original dual,
and the fibre over any one frequency is a full line over the residue
field. Character orthogonality averages the ambient transform along
that line with the factor 1/#k. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- The ambient frequencies that extend an original frequency are
precisely the translates by multiples of the defining normal. -/
theorem hyperplaneFrequency_fibre (I : Vec k n →ₗ[k] Vec k (n+1)) (inj : Function.Injective I)
    (Λ : Vec k (n+1)) (nz : Λ≠0) (image : I.range=(dotProductEquiv k _ Λ).ker)
    (l : Vec k n) : ∃ A : Vec k (n+1), quotientFourierFrequency I A=l ∧
      ∀ B, quotientFourierFrequency I B=l ↔ ∃ t : k, B=A+t • Λ := by
  let D := quotientFourierFrequency I
  obtain ⟨R,inv⟩ := I.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have onto : Function.Surjective D := fun l ↦
    ⟨quotientFourierFrequency R l,quotientFourierFrequency_section R I (fun x ↦ DFunLike.congr_fun inv x) l⟩
  have kill : Λ∈D.ker := by
    apply (dotProductEquiv k (Fin n)).map_eq_zero_iff.mp
    apply LinearMap.ext
    intro x
    change dot (quotientFourierFrequency I Λ) x=0
    rw [quotientFourierFrequency_dot]
    change I x∈(dotProductEquiv k _ Λ).ker
    rw [←image]
    exact ⟨x,rfl⟩
  have rank := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have ker : k ∙ Λ = D.ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr kill) (by rw [finrank_span_singleton nz]; omega)
  obtain ⟨A,rep⟩ := onto l
  refine ⟨A,rep,fun B ↦ ?_⟩
  change D B=l ↔ _
  rw [←rep,←sub_eq_zero,←map_sub,←LinearMap.mem_ker,←ker,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,eq⟩
    exact ⟨t,by rw [eq]; abel⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by abel⟩

variable [Fintype k]

/-- Restricting an arbitrary function to a linear hyperplane averages
its Fourier transform over the actual residue field. The displayed
ambient covector can be any extension of the hyperplane frequency. -/
theorem singleFT_hyperplaneAverage (ψ : AddChar k ℂ) (nt : ψ≠1)
    (I : Vec k n →ₗ[k] Vec k m) (inj : Function.Injective I) (Λ : Vec k m)
    (image : I.range=(dotProductEquiv k _ Λ).ker) (g : Vec k m → ℂ) (A : Vec k m) :
    singleFT ψ (g ∘ I) (quotientFourierFrequency I A) =
      (Fintype.card k : ℂ)⁻¹ * ∑ t : k, singleFT ψ g (A+t • Λ) := by
  classical
  let q : ℂ := Fintype.card k
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have filter : Finset.univ.image I = Finset.univ.filter (fun y : Vec k m ↦ dot Λ y=0) := by
    ext y
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    change y∈I.range ↔ y∈(dotProductEquiv k _ Λ).ker
    rw [image]
  have restriction : singleFT ψ (g ∘ I) (quotientFourierFrequency I A) =
      ∑ y : Vec k m, if dot Λ y=0 then g y*ψ (dot A y) else 0 := by
    simp only [singleFT,Function.comp_apply,quotientFourierFrequency_dot]
    rw [←Finset.sum_filter,←filter,Finset.sum_image (fun _ _ _ _ eq ↦ inj eq)]
  have phase (t : k) (y : Vec k m) : g y*ψ (dot (A+t • Λ) y) =
      (g y*ψ (dot A y))*ψ (t*dot Λ y) := by
    change g y*ψ ((A+t • Λ) ⬝ᵥ y) = _
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,AddChar.map_add_eq_mul,mul_assoc]
    rfl
  have orth (b : k) : ∑ t : k, ψ (t*b) = if b=0 then q else 0 := by
    simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift b (AddChar.IsPrimitive.of_ne_one nt)
  rw [restriction]
  change _ = q⁻¹ * ∑ t : k, ∑ y : Vec k m, g y*ψ (dot (A+t • Λ) y)
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [phase,←Finset.mul_sum,orth]
  by_cases van : dot Λ y=0
  · simp only [van,ite_true]
    field_simp
  · simp [van]

/-- The translated endpoints are restricted to the same hyperplane.
This identity holds also at the zero displacement and frequency. -/
theorem correlationFT_hyperplaneAverage (ψ : AddChar k ℂ) (nt : ψ≠1)
    (I : Vec k n →ₗ[k] Vec k m) (inj : Function.Injective I) (Λ : Vec k m)
    (image : I.range=(dotProductEquiv k _ Λ).ker) (g : Vec k m → ℂ) (h : Vec k n) (A : Vec k m) :
    correlationFT ψ (g ∘ I) h (quotientFourierFrequency I A) =
      (Fintype.card k : ℂ)⁻¹ * ∑ t : k, correlationFT ψ g (I h) (A+t • Λ) := by
  simpa only [correlationFT,Function.comp_def,map_add] using
    singleFT_hyperplaneAverage ψ nt I inj Λ image (fun y ↦ g (y+I h)*g y) A

/-- Exact form used in the determinant and hyperplane-section counts. The compatible equations may have
different nonzero scalar factors. Only their zero indicators on the
original hyperplane enter the centered correlation. -/
theorem determinantSection_correlationAverage (ψ : AddChar k ℂ) (nt : ψ≠1)
    (F : Poly k 8) (G : Poly k 9) (I : Vec k 8 →ₗ[k] Vec k 9) (inj : Function.Injective I)
    (Λ : Vec k 9) (nz : Λ≠0) (image : I.range=(dotProductEquiv k _ Λ).ker)
    (zeros : ∀ x, eval x F=0 ↔ eval (I x) G=0) (l : Vec k 8) :
    ∃ A : Vec k 9, (∀ B, quotientFourierFrequency I B=l ↔ ∃ t : k, B=A+t • Λ) ∧
      ∀ h, correlationFT ψ (centered F Set.univ) h l =
        (Fintype.card k : ℂ)⁻¹ * ∑ t : k, correlationFT ψ (centered G Set.univ) (I h) (A+t • Λ) := by
  obtain ⟨A,rep,fibre⟩ := hyperplaneFrequency_fibre I inj Λ nz image l
  have centres : centered F Set.univ=centered G Set.univ ∘ I := by
    funext x
    by_cases z : eval x F=0
    · simp [centered,z,(zeros x).mp z]
    · simp [centered,z,mt (zeros x).mpr z]
  refine ⟨A,fibre,fun h ↦ ?_⟩
  rw [centres,←rep]
  exact correlationFT_hyperplaneAverage ψ nt I inj Λ image (centered G Set.univ) h A

end DimensionGrowth
