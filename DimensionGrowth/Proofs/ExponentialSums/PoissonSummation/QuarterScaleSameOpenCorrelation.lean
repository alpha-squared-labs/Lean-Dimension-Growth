/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSameOpenPrimeBudget
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Original-coordinate nonopposite rows on a marked eight-variable
quotient give the quarter-scale physical average on its entire pullback. -/
public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- Numerical table on the effective residue quotient. All marked data
are those of the endpoint chosen for the single transform. -/
@[expose] def QuarterScaleMarkedRows (n : ℕ)
    (family : (k : Type) → [Field k] → Poly k n → Prop)
    (Marked : (k : Type) → [Field k] → Poly k n → ℕ → Type)
    (data : ∀ {k : Type} [Field k] {F : Poly k n} {b : ℕ},Marked k F b → QuarterScaleResidue F b) (b : ℕ) : Prop :=
  ∃ (d p : ℕ) (C : ℝ) (table : List (ℝ × ℕ)),0<C ∧ (∀ a∈table,5*a.1-a.2≤19) ∧
    ∀ (k : Type) [Field k] [Fintype k] {F : Poly k n} (Z : Marked k F b),p<ringChar k →
      family k F → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ (data Z).endpoint.original ψ (front y) (back y) true) table d C

theorem quarterScale_sameOpenCorrelation (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) (b : ℕ)
    (family : (k : Type) → [Field k] → Poly k n → Prop)
    (Marked : (k : Type) → [Field k] → Poly k n → ℕ → Type)
    (data : ∀ {k : Type} [Field k] {F : Poly k n} {b : ℕ},Marked k F b → QuarterScaleResidue F b)
    (localRows : QuarterScaleMarkedRows n family Marked data b)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) :
    ∃ (v T : ℝ) (p : ℕ), 0≤v ∧ ∀ B≥T,∀ t : ℝ,∀ ht : 0<t,t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)),I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))),I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] {F : Poly k n} (Z : Marked k F b),p<ringChar k → family k F →
        let red := fun h : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ h
        let E := data Z
        let S := E.quotient ⁻¹' {x | geomGrid E.endpoint.openSet x}
        ∀ D : Finset (Vec (𝓞 K) n),(D : Set _)⊆shiftPool (K:=K) n I B →
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n,shiftProduct basis w t ht h x*
            (centered F S (red x+red h)*centered F S (red x))‖)/(B^(1/4:ℝ))^n ≤
            v*B^((n:ℝ)-13/4)+(∑ h∈D,‖∑' x : Vec (𝓞 K) n,shiftProduct basis w t ht h x*
              (if appendMask S (red h) (red x) then (oppositePhysicalKernel F (red h) (red x):ℂ) else 0)‖)/(B^(1/4:ℝ))^n := by
  obtain ⟨a,p,C,baseTable,cp,weights,ordinary⟩ := localRows
  let table := quotientFrequencyTable (n-8) baseTable
  have exps := quotientFrequency_quarterExponent hn baseTable (fun x hx ↦ (weights x hx).trans_eq (by norm_num))
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 8 n a
  let M := max 1 C
  have mo : 1≤M := le_max_left ..
  obtain ⟨v,vp,estimate⟩ := fixedTable_kernelAverage budget K n d table basis w M mo
  refine ⟨v,max 2 ((2:ℝ)^finrank ℚ K*M+1),p,vp,?_⟩
  intro B large t ht vol W finite outer I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F Z high shape red E S D pool
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let corr (h x : Vec k n) := centered F S (x+h)*centered F S x
  let on (h x : Vec k n) := if appendMask S h x then (oppositePhysicalKernel F h x:ℂ) else 0
  let g (h x : Vec k n) := corr h x-on h x
  let O (z : Vec k (n+n)) := scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  have ft (h l : Vec k n) : singleFT ψ (g h) l=O (Fin.append h l) := by
    have head : front (Fin.append h l)=h := funext (Fin.append_left h l)
    have tail : back (Fin.append h l)=l := funext (Fin.append_right h l)
    have additive : singleFT ψ (g h) l=correlationFT ψ (centered F S) h l-singleFT ψ (on h) l := by
      simp only [singleFT,g,corr,correlationFT,sub_mul,Finset.sum_sub_distrib]
    rw [additive,centeredCorrelation_scalarSplit ψ nt,scalarPiece_opposite_physical ψ nt]
    simp only [O,head,tail,on,add_sub_cancel_right]
  have rowsM : rows O table d M := by
    have eff := ordinary k Z high shape ψ nt
    simp only [original_pair_scalarPiece] at eff
    have pulled := lift k E.quotient E.onto ψ nt E.endpoint.F {x | geomGrid E.endpoint.openSet x}
      (fun _ _ a t ↦ a*t*(a+t)≠0) C baseTable cp.le eff
    rw [←E.equation] at pulled
    obtain ⟨loci,size,point⟩ := pulled
    refine ⟨loci,size,?_⟩
    intro z
    obtain ⟨e,mem,inside,bound⟩ := point z
    exact ⟨e,mem,inside,bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have two : 2≤B := (le_max_left ..).trans large
  have bp : 0<B := by linarith
  have room : (2:ℝ)^finrank ℚ K*M<B := by linarith [(le_max_right (2:ℝ) ((2:ℝ)^finrank ℚ K*M+1)).trans large]
  have nonopp := estimate (1/4) (by norm_num) (by norm_num) exps B t ht two room vol I J
    (by norm_num;exact small) (by norm_num;exact big) apart ψ nt g D
    (fun h hit i ↦ ⟨(pool hit).1 i,(pool hit).2.1 i,fun v ↦ ((pool hit).2.2 i v).trans (le_mul_of_one_le_left bp.le mo)⟩)
    O rowsM (fun h _ l ↦ (congrArg norm (ft (red h) l)).le)
  let phys (f : Vec k n → Vec k n → ℂ) (h) := ∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*f (red h) (red x)
  have ws := shiftProduct_cutoffEndpoints basis u w hw t ht (A*B) finite outer
  have summable (f : Vec k n → Vec k n → ℂ) (h) :
      Summable (fun x : Vec (𝓞 K) n ↦ shiftProduct basis w t ht h x*f (red h) (red x)) :=
    summable_of_hasFiniteSupport ((ws h).1.subset fun x hits ↦ left_ne_zero_of_mul hits)
  have bound (h) : ‖phys corr h‖≤‖phys g h‖+‖phys on h‖ := by
    have add : phys g h+phys on h=phys corr h := by
      dsimp only [phys]
      rw [←(summable g h).tsum_add (summable on h)]
      apply tsum_congr
      intro x
      rw [←mul_add,show g (red h) (red x)+on (red h) (red x)=corr (red h) (red x) from sub_add_cancel ..]
    exact (congrArg norm add.symm).le.trans (norm_add_le ..)
  let den := (B^(1/4:ℝ))^n
  have pos : 0≤den := pow_nonneg (Real.rpow_nonneg bp.le _) _
  have reduce := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h (_ : h∈D) ↦ bound h)) pos
  rw [Finset.sum_add_distrib,add_div] at reduce
  change (∑ h∈D,‖phys corr h‖)/den≤_
  apply reduce.trans
  have regular : (∑ h∈D,‖phys g h‖)/den≤v*B^((n:ℝ)-13/4) := by
    simpa only [show ∀ x : ℝ,x-3-1/4=x-13/4 from fun _ ↦ by ring] using nonopp
  exact add_le_add regular le_rfl

end DimensionGrowth
