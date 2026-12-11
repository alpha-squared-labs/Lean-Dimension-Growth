/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.ShiftedSmoothCubicSums
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PartialPoissonSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Uniform estimates for the complete nonopposite contribution to
the shifted, centered cubic count on the original integer lattice. -/

public noncomputable section
open MvPolynomial NumberField
open scoped SchwartzMap Classical
namespace DimensionGrowth

theorem shiftProduct_as_cutoffPair {K : Type} [Field K] {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ)) (t : ℝ) (ht : 0<t) (h x : Vec (𝓞 K) n) :
    shiftProduct b w t ht h x=((cutoffProduct b u t (x+h)*cutoffProduct b u t x:ℝ):ℂ) := by
  simp only [shiftProduct,cutoffProduct,Pi.add_apply,map_add,Int.cast_add,scaledCorrelationWeight_apply,
    smul_eq_mul,hw,div_eq_inv_mul,Finset.prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod]

/-- The original shift-product cutoff is completed only in the m
smooth coordinates. Each full physical nonopposite kernel, including
both scalar normalizations, is O(B^s N(Q)^(m/2)). -/
theorem smoothBlockNonopposite (weil : Claim.smoothLeadingFormSum) (K : Type) [Field K] [NumberField K]
    (m s : ℕ) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (hA : 1≤A) :
    ∃ C ≥ (0:ℝ), ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (_hQ : Q≠⊥)
      (B t : ℝ) (ht : 0<t), 1≤B → B≤(Q.absNorm:ℝ) → t^(Module.finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      letI := Ideal.Quotient.field Q
      ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → Nat.Coprime 3 (ringChar (𝓞 K ⧸ Q)) →
      ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)), F.IsHomogeneous 3 →
      let F₀ := freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) F
      F₀≠0 → singularCone (geometric F₀)⊆{0} → ∀ h : Vec (𝓞 K) (m+s),
      let red := fun x : Vec (𝓞 K) (m+s) ↦ (Ideal.Quotient.mk Q) ∘ x
      let term := fun x : Vec (𝓞 K) (m+s) ↦ shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ F (red h) (red x)
      Summable term ∧ ‖∑' x,term x‖≤C*B^s*(Q.absNorm:ℝ)^((m:ℝ)/2) := by
  classical
  obtain ⟨c,cp,partialBound⟩ := partialPoisson_of_completeSlices K m s b w A hA
  refine ⟨c*(2:ℝ)^m,mul_nonneg cp (by positivity),?_⟩
  intro Q _ _ hQ B t ht one big scale outer
  let _ := Ideal.Quotient.field Q
  intro ψ nontriv hc F hom F₀ nonzero smooth h red term
  let q : ℝ := Q.absNorm
  let X := (2:ℝ)^m*q^((m:ℝ)/2)
  have xp : 0≤X := mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have card : Fintype.card (𝓞 K ⧸ Q)=Q.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  let g := nonoppositePhysicalKernel ψ F (red h)
  have freq (z : Vec (𝓞 K ⧸ Q) s) (v : Vec (𝓞 K ⧸ Q) m) : ‖singleFT ψ (fun x ↦ g (Fin.append x z)) v‖≤X := by
    have bound := shiftedSmoothCubic_nonoppositeFT weil ψ nontriv F hom hc nonzero smooth (front (red h)) v z (back (red h))
    rw [show Fin.append (front (red h) : Vec (𝓞 K ⧸ Q) m) (back (red h))=red h from Fin.append_castAdd_natAdd] at bound
    simpa only [g,X,q,residueSize,card] using bound
  have ends {j : ℕ} (d : Vec (𝓞 K) j) :
      (∀ x,‖shiftProduct b w t ht d x‖≤1) ∧
      (∀ x,shiftProduct b w t ht d x≠0 → ∀ i,integralWidth (x i:K) (A*B)) := by
    have pair := shiftProduct_as_cutoffPair b u w (fun z ↦ (hw z).1) t ht d
    have unit (x : Vec (𝓞 K) j) := cutoffProduct_unit b (fun z ↦ (hw z).2) t x
    constructor
    · intro x
      rw [pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (unit _).1 (unit _).1)]
      exact (mul_le_of_le_one_right (unit _).1 (unit _).2).trans (unit _).2
    · intro x hit
      rw [pair,Complex.ofReal_ne_zero] at hit
      exact outer j x (right_ne_zero_of_mul hit)
  obtain ⟨sum,bound⟩ := partialBound Q hQ B t ht one big scale ψ nontriv g X xp freq h
    (ends (front h)).2 (fun z ↦ ⟨(ends (back h)).1 z,(ends (back h)).2 z⟩)
  refine ⟨sum,bound.trans_eq ?_⟩
  dsimp only [X,q]; ring

/-- The same finite real cutoff used by the difference inequality
has exactly the two weighted physical sums at each original shift.
The identity does not require smoothness or a restriction on h. -/
theorem finiteCutoff_centered_physicalSplit {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ))
    (t : ℝ) (ht : 0<t) (finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] :
    letI := Ideal.Quotient.field Q
    ∀ (F : Poly (𝓞 K ⧸ Q) n) (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
    let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
    ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=cutoffProduct b u t x*centeredReal F (red x)) →
    ∀ h : Vec (𝓞 K) n, (finiteShiftPair f f h:ℂ)=
      (∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ F (red h) (red x))+
        ∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ) := by
  let _ := Ideal.Quotient.field Q
  intro F ψ nontriv red f val h
  obtain ⟨f₀,vals,pair⟩ := finiteCutoffCorrelation b u w hw Q (centeredReal F) t ht finite
  have eq : f=f₀ := DFunLike.ext _ _ fun x ↦ (val x).trans (vals x).symm
  have corr := pair h
  change (finiteShiftPair f₀ f₀ h:ℂ)=∑' x,shiftProduct b w t ht h x*
    ((centeredReal F (red x+red h):ℂ)*(centeredReal F (red x):ℂ)) at corr
  rw [eq,corr]
  have supported : (Function.support (shiftProduct b w t ht h)).Finite := finite.subset fun x ne ↦ by
    by_contra zero
    exact ne (by rw [shiftProduct_as_cutoffPair b u w hw,Function.notMem_support.mp zero,mul_zero,Complex.ofReal_zero])
  have sum (G : Vec (𝓞 K) n → ℂ) : Summable (fun x ↦ shiftProduct b w t ht h x*G x) :=
    summable_of_hasFiniteSupport (supported.subset fun x ne ↦ left_ne_zero_of_mul ne)
  simp_rw [centeredReal_coe,centered_product_physical ψ nontriv F,mul_add]
  exact (sum _).tsum_add (sum _)

end DimensionGrowth
