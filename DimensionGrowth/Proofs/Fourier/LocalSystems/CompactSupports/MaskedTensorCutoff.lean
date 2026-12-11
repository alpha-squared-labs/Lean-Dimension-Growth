/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftBudget
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The physical weight and residue mask in the finite difference are the
same ones used by the tensor Poisson identity. -/

public noncomputable section
open NumberField MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- Identifies the real residue indicator used by the finite Fourier
expansion with the integral congruence, including its centering constant. -/
theorem centeredReal_integralReduction {K : Type} [Field K] [NumberField K] {n : ℕ}
    (J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)] :
    letI := Ideal.Quotient.field J
    ∀ (F : Poly (𝓞 K) n) (x : Vec (𝓞 K) n),
      centeredReal (map (Ideal.Quotient.mk J) F) ((Ideal.Quotient.mk J) ∘ x)=integralCentered F J x := by
  let := Ideal.Quotient.field J
  intro F x
  have size : Fintype.card (𝓞 K ⧸ J)=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  simp only [centeredReal,integralCentered,←MvPolynomial.map_eval,Ideal.Quotient.eq_zero_iff_mem,size]

/-- Any unit-interval residue mask multiplied into the real tensor
cutoff gives the finite weight, the pointwise envelope, the original box
support and the matching Poisson correlation at every actual displacement. -/
theorem finiteCutoff_maskedCentered {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hu : ∀ z, w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (t : ℝ) (ht : 0<t) (R : ℝ)
    (finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite)
    (outer : ∀ x : Vec (𝓞 K) n, cutoffProduct b u t x≠0 → (fun i ↦ (x i:K))∈integralBox K n R)
    (J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)] :
    letI := Ideal.Quotient.field J
    ∀ (F : Poly (𝓞 K) n) (mask : Vec (𝓞 K ⧸ J) n→ℝ), (∀ x, 0≤mask x ∧ mask x≤1) →
      let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
      let G := map (Ideal.Quotient.mk J) F
      let g := fun y ↦ mask y*centeredReal G y
      ∃ f : Vec (𝓞 K) n →₀ ℝ,
        (∀ x, f x=cutoffProduct b u t x*(mask (red x)*integralCentered F J x)) ∧
        (∀ x∈f.support, (fun i ↦ (x i:K))∈integralBox K n R) ∧
        (∀ x, |f x|≤|integralCentered F J x|) ∧
        ∀ h, (finiteShiftPair f f h:ℂ) = ∑' x : Vec (𝓞 K) n, shiftProduct b w t ht h x*
          ((g (red x+red h):ℂ)*(g (red x):ℂ)) := by
  let := Ideal.Quotient.field J
  intro F mask unit red G g
  obtain ⟨f,values,poisson⟩ := finiteCutoffCorrelation b u w (fun z ↦ (hu z).1) J g t ht finite
  have val (x) : f x=cutoffProduct b u t x*(mask (red x)*integralCentered F J x) := by
    exact (values x).trans (congrArg (fun a ↦ cutoffProduct b u t x*(mask (red x)*a))
      (centeredReal_integralReduction J F x))
  have bound (x : Vec (𝓞 K) n) : |cutoffProduct b u t x|≤1 := by
    have nonneg : 0≤cutoffProduct b u t x := Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ (hu _).2.1
    rw [abs_of_nonneg nonneg]
    apply Finset.prod_le_one₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ (hu _).2.1)
    exact fun i _ ↦ Finset.prod_le_one₀ (fun j _ ↦ (hu _).2.1) (fun j _ ↦ (hu _).2.2)
  refine ⟨f,val,fun x hx ↦ outer x ?_,?_,poisson⟩
  · exact left_ne_zero_of_mul (show cutoffProduct b u t x*(mask (red x)*integralCentered F J x)≠0 by
      rw [←val]; exact Finsupp.mem_support_iff.mp hx)
  · intro x
    rw [val]
    simpa only [one_mul,Function.comp_apply] using integralCentered_mask_bound F J (cutoffProduct b u t) (mask ∘ red) bound
      (fun y ↦ unit (red y)) x

/-- For the characteristic function of the actual residue open, the
same masked real factor is exactly the complex centered function in scalarPiece. -/
theorem centeredReal_open_coe {k : Type} [Field k] [Fintype k] {n : ℕ} (F : Poly k n)
    (S : Set (Vec k n)) (x : Vec k n) :
    (((if x∈S then (1:ℝ) else 0)*centeredReal F x:ℝ):ℂ)=centered F S x := by
  by_cases mem : x∈S <;> by_cases zero : eval x F=0 <;> simp [centered,centeredReal,mem,zero]

/-- The concrete open used by the finite-field row gives exactly the two
complex centered factors in the Poisson identity on the same difference. -/
theorem finiteCutoff_openCentered {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hu : ∀ z, w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (t : ℝ) (ht : 0<t) (R : ℝ)
    (finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite)
    (outer : ∀ x : Vec (𝓞 K) n, cutoffProduct b u t x≠0 → (fun i ↦ (x i:K))∈integralBox K n R)
    (J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)] :
    letI := Ideal.Quotient.field J
    ∀ (F : Poly (𝓞 K) n) (S : Set (Vec (𝓞 K ⧸ J) n)),
      let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
      let G := map (Ideal.Quotient.mk J) F
      ∃ f : Vec (𝓞 K) n →₀ ℝ,
        (∀ x, f x=if red x∈S then cutoffProduct b u t x*integralCentered F J x else 0) ∧
        (∀ x∈f.support, (fun i ↦ (x i:K))∈integralBox K n R) ∧
        (∀ x, |f x|≤|integralCentered F J x|) ∧
        ∀ h, (finiteShiftPair f f h:ℂ) = ∑' x : Vec (𝓞 K) n, shiftProduct b w t ht h x*
          (centered G S (red x+red h)*centered G S (red x)) := by
  let := Ideal.Quotient.field J
  intro F S red G
  let mask (x : Vec (𝓞 K ⧸ J) n) : ℝ := if x∈S then 1 else 0
  have unit x : 0≤mask x ∧ mask x≤1 := by dsimp only [mask]; split <;> norm_num
  obtain ⟨f,values,support,bound,eq⟩ := finiteCutoff_maskedCentered b u w hu t ht R finite outer J F mask unit
  refine ⟨f,?_,support,bound,?_⟩
  · intro x
    rw [values x]
    by_cases inside : red x∈S <;> simp [red,mask] at inside ⊢
  · intro h
    simpa only [mask,centeredReal_open_coe] using eq h

end DimensionGrowth
