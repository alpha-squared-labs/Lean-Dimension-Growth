/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOppositeAverage
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The one-third mean of the original masked correlations, from the
joint table for the nonopposite scalars and the separately controlled
opposite physical kernel. -/
@[expose] public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

def PlaneBaseNonoppositeRows (n : ℕ) : Prop :=
  ∃ (p b : ℕ) (A : ℝ) (T : List (ℝ × ℕ)), 1≤A ∧
    (∀ a∈T,(1+(1:ℝ)/3)*a.1-(1/3)*a.2≤(n:ℝ)-3-1/3) ∧
    ∀ (k : Type) [Field k] [Fintype k] (G : Poly k n), p<ringChar k → geoForm 3 G →
      singularCodim G 3 → geomNormal G 4 4 (fun M ↦ containsPlane M.base) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun z : Vec k (n+n) ↦
        scalarPiece ψ G {x | (hessian G x).rank=8} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) T b A

theorem planeBase_primeCorrelation (gauss : Claim.quadraticAndScalarSums) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (fit : 8≤n)
    (localRows : PlaneBaseNonoppositeRows n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ (p : ℕ) (C B₀ : ℝ), 0≤C ∧ ∀ B ≥ B₀, ∀ t : ℝ, ∀ ht : 0<t,t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite → (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(2/3:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(4/3:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (G : Poly k n), p<ringChar k → geoForm 3 G → singularCodim G 3 →
          (geomNormal G 4 4 fun M ↦ containsPlane M.base) →
          let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
          let S := {x | (hessian G x).rank=8}
          ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
            (∑ h∈D, ‖∑' x : Vec (𝓞 K) n,shiftProduct basis w t ht h x*
              (centered G S (red x+red h)*centered G S (red x))‖)/(B^(1/3:ℝ))^n
              ≤ C*B^((n:ℝ)-3-1/3) := by
  obtain ⟨p,b,M,T,mo,tests,ordinary⟩ := localRows
  obtain ⟨v,vp,pay⟩ := fixedTable_kernelAverage budget
    K n b T basis w M mo
  obtain ⟨e,R,ep,opposite⟩ := planeBase_maskedOppositeAverage gauss budget K n fit basis u w hw A ao
  refine ⟨max 3 p,v+e,max R (max 2 ((2:ℝ)^finrank ℚ K*M+1)),add_nonneg vp ep,?_⟩
  intro B high t ht vol W finite outer I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ G char geo cod shape red S D pool
  obtain ⟨late,two,room⟩ := (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)).mp high
  have bp : 0<B := by linarith
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let op (h x : Vec k n) := if appendMask S h x then (oppositePhysicalKernel G h x:ℂ) else 0
  let corr (h x : Vec k n) := centered G S (x+h)*centered G S x
  let g (h x : Vec k n) := corr h x-op h x
  let V (z : Vec k (n+n)) := scalarPiece ψ G S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  have transform (h l : Vec k n) : singleFT ψ (g h) l=V (Fin.append h l) := by
    have sub : singleFT ψ (g h) l=singleFT ψ (corr h) l-singleFT ψ (op h) l := by
      simp only [g,singleFT,sub_mul,Finset.sum_sub_distrib]
    rw [sub,show singleFT ψ (corr h) l=correlationFT ψ (centered G S) h l from rfl,
      centeredCorrelation_scalarSplit ψ nt,scalarPiece_opposite_physical ψ nt,add_sub_cancel_right]
    simp only [V,show front (Fin.append h l)=h from funext (Fin.append_left h l),
      show back (Fin.append h l)=l from funext (Fin.append_right h l)]
  have avg := pay (1/3) (by norm_num) (by norm_num) tests B t ht two (by linarith) vol I J
    (by norm_num;exact small) (by norm_num;exact big) apart ψ nt g D
    (fun h hit i ↦ ⟨(pool hit).1 i,(pool hit).2.1 i,fun v ↦ ((pool hit).2.2 i v).trans (le_mul_of_one_le_left bp.le mo)⟩)
    V (ordinary k G ((le_max_right ..).trans_lt char) geo cod shape ψ nt)
    (fun h _ l ↦ (congrArg norm (transform (red h) l)).le)
  have opp := opposite B late t ht vol finite outer I J small big apart.symm G ((le_max_left ..).trans_lt char) geo cod shape D pool
  let phys (f : Vec k n → Vec k n → ℂ) (h) := ∑' x : Vec (𝓞 K) n,shiftProduct basis w t ht h x*f (red h) (red x)
  have summable (f : Vec k n → Vec k n → ℂ) (h) :
      Summable (fun x : Vec (𝓞 K) n ↦ shiftProduct basis w t ht h x*f (red h) (red x)) :=
    summable_of_hasFiniteSupport ((shiftProduct_cutoffEndpoints basis u w hw t ht (A*B) finite outer h).1.subset
      fun x hits ↦ left_ne_zero_of_mul hits)
  have each (h) : ‖phys corr h‖≤‖phys g h‖+‖phys op h‖ := by
    have add : phys corr h=phys g h+phys op h := by
      dsimp only [phys]
      rw [←(summable g h).tsum_add (summable op h)]
      apply tsum_congr
      intro x
      rw [←mul_add,show g (red h) (red x)+op (red h) (red x)=corr (red h) (red x) from sub_add_cancel ..]
    rw [add];exact norm_add_le .. 
  let den := (B^(1/3:ℝ))^n
  have bd := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h (_ : h∈D) ↦ each h))
    (show 0≤den from pow_nonneg (Real.rpow_nonneg bp.le _) _)
  rw [Finset.sum_add_distrib,add_div] at bd
  refine bd.trans ((add_le_add avg ?_).trans_eq (add_mul ..).symm)
  simpa only [op,phys,den,show ∀ x : ℝ,x-3-1/3=x-10/3 from fun _ ↦ by ring] using opp

end DimensionGrowth
