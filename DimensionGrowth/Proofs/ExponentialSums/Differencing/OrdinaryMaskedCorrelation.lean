/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
import all DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! Complete the full opposite-scalar term on the ordinary displacements.
The cost of the deleted endpoints stays on the original physical lattice. -/

public noncomputable section
open NumberField MvPolynomial
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- Adding back the missing physical opposite-scalar values replaces the
masked opposite transform by the full-space transform at every frequency. -/
theorem centered_open_add_deletedOpposite_FT {k : Type} [Field k] [Fintype k] {n : ℕ}
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (F : Poly k n) (S : Set (Vec k n)) (h l : Vec k n) :
    singleFT ψ (fun x ↦ centered F S (x+h)*centered F S x+
      (if appendMask S h x then 0 else (oppositePhysicalKernel F h x:ℂ))) l =
      scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) h l +
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) h l := by
  let opp := fun x ↦ (oppositePhysicalKernel F h x:ℂ)
  let on := fun x ↦ if appendMask S h x then opp x else 0
  let off := fun x ↦ if appendMask S h x then 0 else opp x
  have linear (f g : Vec k n→ℂ) : singleFT ψ (fun x ↦ f x+g x) l=singleFT ψ f l+singleFT ψ g l := by
    simp only [singleFT,add_mul,Finset.sum_add_distrib]
  have split : singleFT ψ on l+singleFT ψ off l=singleFT ψ opp l := by
    rw [←linear]; congr 1; funext x; by_cases mem : appendMask S h x <;> simp [on,off,mem]
  have full : singleFT ψ opp l=scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) h l := by
    simpa only [appendMask,Set.mem_univ,and_self,ite_true,opp] using
      (scalarPiece_opposite_physical ψ nontriv F Set.univ h l).symm
  rw [linear]
  change correlationFT ψ (centered F S) h l+singleFT ψ off l=_
  rw [centeredCorrelation_scalarSplit ψ nontriv,scalarPiece_opposite_physical ψ nontriv F S,
    add_assoc,show singleFT ψ (fun x ↦ if appendMask S h x then (oppositePhysicalKernel F h x:ℂ) else 0) l=
      singleFT ψ on l from rfl,split,full]

/-- The actual original-basis correlation weight has the support, norm
and both endpoint width bounds required by the physical deletion count. -/
theorem shiftProduct_cutoffEndpoints {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z, w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (t : ℝ) (ht : 0<t) (R : ℝ)
    (finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite)
    (outer : ∀ x : Vec (𝓞 K) n, cutoffProduct b u t x≠0 → ∀ i, integralWidth (x i:K) R)
    (h : Vec (𝓞 K) n) : (Function.support (shiftProduct b w t ht h)).Finite ∧
      (∀ x, ‖shiftProduct b w t ht h x‖≤1) ∧
      ∀ x, shiftProduct b w t ht h x≠0 → ∀ i, integralWidth (x i:K) R ∧ integralWidth ((x+h) i:K) R := by
  let W := cutoffProduct (m:=n) b u t
  have eq (x) : shiftProduct b w t ht h x=((W (x+h)*W x:ℝ):ℂ) := by
    simp only [shiftProduct,W,cutoffProduct,Pi.add_apply,map_add,Int.cast_add,scaledCorrelationWeight_apply,
      smul_eq_mul,fun z ↦ (hw z).1,div_eq_inv_mul,Finset.prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod]
  have ends (x) (hit : shiftProduct b w t ht h x≠0) : W (x+h)≠0 ∧ W x≠0 := by
    rw [eq,Complex.ofReal_ne_zero] at hit
    exact ⟨left_ne_zero_of_mul hit,right_ne_zero_of_mul hit⟩
  have unit (x) : 0≤W x ∧ W x≤1 := cutoffProduct_unit b (fun z ↦ (hw z).2) t x
  refine ⟨finite.subset (fun x hx ↦ (ends x hx).2),fun x ↦ ?_,fun x hx i ↦
    ⟨outer x (ends x hx).2 i,outer (x+h) (ends x hx).1 i⟩⟩
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (unit _).1 (unit _).1)]
  exact (mul_le_of_le_one_right (unit _).1 (unit _).2).trans (unit _).2

/-- On any prescribed finite set H outside E, one masked nonopposite
table and one full-space opposite table bound the finite correlation.
The last summand is the norm of the missing physical sum at each h. -/
theorem fifthScale_ordinaryMaskedAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n c d : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ))
    (M : ℝ) (one : 1≤M) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t),
    t^(Module.finrank ℚ K)=B → let L := B^(1/5:ℝ)
    ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(4/5:ℝ)))
      (big : Q∈primeDyad K (B^(6/5:ℝ))), Q≠P →
    letI : Q.IsMaximal := big.2.1.isMaximal big.1
    letI := Ideal.Quotient.field Q
    ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
    ∀ (F : Poly (𝓞 K ⧸ Q) n) (S E : Set (Vec (𝓞 K ⧸ Q) n)) (f : Vec (𝓞 K) n →₀ ℝ),
    let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
    ∀ H : Finset (Vec (𝓞 K) n), (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
      (∀ h∈H, red h∉E) →
      (∀ h∈H, (finiteShiftPair f f h:ℂ) = ∑' x : Vec (𝓞 K) n, shiftProduct b w t ht h x*
        (centered F S (red x+red h)*centered F S (red x))) →
      ∀ C₁ C₂ : ℝ, 0≤C₁ → 0≤C₂ → C₁+C₂≤M →
      fitsFifth (fun z ↦ if front z∈E then 0 else scalarPiece ψ F S
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C₁ c →
      fitsFifth (fun z ↦ if front z∈E then 0 else scalarPiece ψ F Set.univ
        (fun _ _ a r ↦ r≠0 ∧ a = -r) (front z) (back z)) C₂ d →
      (∑ h∈H, |finiteShiftPair f f h|)/L^n ≤ C*B^((n:ℝ)-16/5) +
        (∑ h∈H, ‖∑' x : Vec (𝓞 K) n, shiftProduct b w t ht h x*
          (if appendMask S (red h) (red x) then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/L^n := by
  obtain ⟨C,cp,estimate⟩ := fifthScaleKernelAverage budget K n (c+d) b w M one
  refine ⟨C,max 2 ((2:ℝ)^Module.finrank ℚ K*M+1),cp,?_⟩
  intro B large t ht volume L P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv F S E f red H shifts outside identity C₁ C₂ p₁ p₂ amp first second
  obtain ⟨loP,loQ,hiQ,apart⟩ := dyadicWindows large P Q small big
  let k := 𝓞 K ⧸ Q
  let A (h x : Vec k n) := centered F S (x+h)*centered F S x
  let missing (h x : Vec k n) := if appendMask S h x then 0 else (oppositePhysicalKernel F h x:ℂ)
  let g (h x : Vec k n) := A h x+missing h x
  let V₁ (z : Vec k (n+n)) := if front z∈E then 0 else scalarPiece ψ F S
    (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  let V₂ (z : Vec k (n+n)) := if front z∈E then 0 else scalarPiece ψ F Set.univ
    (fun _ _ a r ↦ r≠0 ∧ a = -r) (front z) (back z)
  have table := (fitsFifth_add p₁ p₂ first second).monoConstant amp
  have transformed (h) (mem : h∈H) (l) : ‖singleFT ψ (g (red h)) l‖ ≤ ‖V₁ (Fin.append (red h) l)+V₂ (Fin.append (red h) l)‖ := by
    have left : front (Fin.append (red h) l)=red h := funext (Fin.append_left (red h) l)
    have right : back (Fin.append (red h) l)=l := funext (Fin.append_right (red h) l)
    rw [show singleFT ψ (g (red h)) l=_ from centered_open_add_deletedOpposite_FT ψ nontriv F S (red h) l]
    simp only [V₁,V₂,left,right,outside h mem,ite_false,le_refl]
  let phys (G : Vec k n→Vec k n→ℂ) (h : Vec (𝓞 K) n) :=
    ∑' x : Vec (𝓞 K) n, shiftProduct b w t ht h x*G (red h) (red x)
  have regular : (∑ h∈H, ‖phys g h‖)/L^n≤C*B^((n:ℝ)-16/5) :=
    estimate B t ht ((le_max_left ..).trans large) volume P Q big.1 small.1
      (Ideal.isCoprime_of_isMaximal distinct.symm) loP loQ hiQ apart ψ nontriv H shifts g
      (fun z ↦ V₁ z+V₂ z) table transformed
  have summable (G : Vec k n→Vec k n→ℂ) (h : Vec (𝓞 K) n) :
      Summable (fun x : Vec (𝓞 K) n ↦ shiftProduct b w t ht h x*G (red h) (red x)) :=
    (numberFieldWeightPoisson b Q big.1 ψ nontriv (fun i j ↦ scaledCorrelationWeight w t ht (b.equivFun (h i) j))
      (G (red h))).2.summable
  have each (h) (mem : h∈H) : |finiteShiftPair f f h|≤‖phys g h‖+‖phys missing h‖ := by
    have split : phys g h=phys A h+phys missing h := by
      dsimp only [phys,g]
      simp_rw [mul_add]
      exact (summable A h).tsum_add (summable missing h)
    have atH : (finiteShiftPair f f h:ℂ)=phys A h := identity h mem
    calc _ = ‖(finiteShiftPair f f h:ℂ)‖ := by simp
         _ = ‖phys g h-phys missing h‖ := by rw [split,atH,add_sub_cancel_right]
         _ ≤ _ := norm_sub_le ..
  have bp : 0<B := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ((le_max_left ..).trans large)
  have pos : 0≤L^n := pow_nonneg (Real.rpow_nonneg bp.le _) n
  have div := div_le_div_of_nonneg_right (Finset.sum_le_sum each) pos
  rw [Finset.sum_add_distrib,add_div] at div
  exact div.trans (add_le_add regular le_rfl)

end DimensionGrowth
