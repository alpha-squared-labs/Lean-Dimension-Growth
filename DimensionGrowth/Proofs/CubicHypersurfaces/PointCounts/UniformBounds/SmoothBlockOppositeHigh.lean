/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePrincipalSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows

/-! The full physical opposite kernel at a positive Hessian rank. Only a
permutation of the original integral coordinates is used in partial Poisson. -/

public noncomputable section
open NumberField MvPolynomial
open scoped SchwartzMap Classical
namespace DimensionGrowth

theorem geometricHessian_rank {k : Type} [Field k] {n : ℕ} (F : Poly k n) (v : Vec k n) :
    (hessian (geometric F) (extendVec (algebraMap k (Alg k)) v)).rank=(hessian F v).rank := by
  rw [geometric,mappedHessian,mappedMatrix_rank]

theorem shiftProduct_unit_width {K : Type} [Field K] [NumberField K] {n j : ℕ}
    (b : Module.Basis (Fin j) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (t : ℝ) (ht : 0<t) (h : Vec (𝓞 K) n) (T : ℝ)
    (outer : ∀ x : Vec (𝓞 K) n,cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) T) :
    (∀ x,‖shiftProduct b w t ht h x‖≤1) ∧
      ∀ x,shiftProduct b w t ht h x≠0 → ∀ i,integralWidth (x i:K) T := by
  have pair := shiftProduct_as_cutoffPair b u w (fun z ↦ (hw z).1) t ht h
  have unit (x : Vec (𝓞 K) n) := cutoffProduct_unit b (fun z ↦ (hw z).2) t x
  constructor
  · intro x
    rw [pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (unit _).1 (unit _).1)]
    exact (mul_le_of_le_one_right (unit _).1 (unit _).2).trans (unit _).2
  · intro x hit
    rw [pair,Complex.ofReal_ne_zero] at hit
    exact outer x (right_ne_zero_of_mul hit)

/-- The uniform constant is chosen before the prime ideal, cubic, original
displacement, nonsingular principal minor, and complementary coordinates. -/
theorem smoothBlockOpposite_highRank (K : Type) [Field K] [NumberField K] (n r s : ℕ) (dim : r+s=n)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (hA : 1≤A) :
    ∃ C ≥ (0:ℝ), ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (_hQ : Q≠⊥)
      (B t : ℝ) (ht : 0<t), 1≤B → B≤(Q.absNorm:ℝ) → t^(Module.finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      letI := Ideal.Quotient.field Q
      ∀ [NeZero (2:𝓞 K ⧸ Q)] [NeZero (3:𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → ringChar (𝓞 K ⧸ Q)≠2 →
      ∀ (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 → ∀ h : Vec (𝓞 K) n,
      let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
      (hessian F (red h)).rank=r →
      let term := fun x ↦ shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ)
      Summable term ∧ ‖∑' x,term x‖≤C*B^s*((Q.absNorm:ℝ)^((r:ℝ)/2)/(Q.absNorm:ℝ)) := by
  obtain ⟨c,cp,partialBound⟩ := partialPoisson_of_completeSlices K r s b w A hA
  refine ⟨c,cp,?_⟩
  intro Q _ _ hQ B t ht one big scale outer
  let _ := Ideal.Quotient.field Q
  intro _ _ ψ nontriv odd F hom h red rank term
  let k := 𝓞 K ⧸ Q
  let q : ℝ := Q.absNorm
  let H := hessian F (red h)
  obtain ⟨p,unit⟩ := symmetric_principalMinor H (hessian_isSymm ..) r rank
  let a := finCongr dim
  let j (i : Fin r) := a (i.castAdd s)
  have ji : Function.Injective j := a.injective.comp (Fin.castAdd_injective r s)
  obtain ⟨σ,ext⟩ := Equiv.Perm.exists_extending_pair j p ji p.injective
  let e := a.trans σ
  have ep : (fun i : Fin r ↦ e (i.castAdd s))=p := funext ext
  let X := q^((r:ℝ)/2)/q
  have qp := zero_lt_one.trans_le (one.trans big)
  have xp : 0≤X := div_nonneg (Real.rpow_nonneg qp.le _) qp.le
  have card : residueSize k=q := by
    change (Fintype.card (𝓞 K ⧸ Q):ℝ)=(Q.absNorm:ℝ)
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  let g (y : Vec k (r+s)) := (oppositePhysicalKernel F (red h) (y ∘ e.symm):ℂ)
  have freq (z : Vec k s) (v : Vec k r) : ‖singleFT ψ (fun x ↦ g (Fin.append x z)) v‖≤X := by
    have bound := oppositePrincipalSlice_FT ψ nontriv odd F hom (red h) e z v (ep ▸ unit)
    rw [show residueSize (𝓞 K ⧸ Q)=q from card] at bound
    exact bound
  let d := h ∘ e
  have ends {j : ℕ} (v : Vec (𝓞 K) j) :=
    shiftProduct_unit_width b u w hw t ht v (A*B) (outer j)
  obtain ⟨sum,bound⟩ := partialBound Q hQ B t ht one big scale ψ nontriv g X xp freq d
    (ends (front d)).2 (fun z ↦ ⟨(ends (back d)).1 z,(ends (back d)).2 z⟩)
  let τ := e.arrowCongr (Equiv.refl (𝓞 K))
  have reorder (y : Vec (𝓞 K) (r+s)) : shiftProduct b w t ht d y=shiftProduct b w t ht h (τ y) := by
    let f (i : Fin n) := ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun ((τ y) i) j)
    have : shiftProduct b w t ht d y=∏ i : Fin (r+s),f (e i) := by
      simp only [f,τ,Equiv.arrowCongr_apply,Equiv.symm_apply_apply,Equiv.refl_apply,d,Function.comp_apply,shiftProduct]
    exact this.trans (e.prod_comp f)
  have per (y : Vec (𝓞 K) (r+s)) :
      shiftProduct b w t ht d y*g ((Ideal.Quotient.mk Q) ∘ y)=term (τ y) := by
    rw [reorder];rfl
  have same := funext per
  rw [same] at sum bound
  refine ⟨τ.summable_iff.mp sum,?_⟩
  simpa only [τ.tsum_eq term] using bound

end DimensionGrowth
