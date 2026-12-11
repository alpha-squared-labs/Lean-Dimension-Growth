/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ResidueEndpointBox
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The masked endpoint correlation of the eight-variable endpoint estimates on the original
number-field lattice. Removing the two endpoint conditions from the
opposite-scalar term costs one reciprocal large-prime norm per deleted
box point, before summing over the small-prime displacements. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

theorem codimTwo_maskedCorrelationAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n b d : ℕ) (hn : 2 ≤ n) (table : List (ℝ × ℕ))
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ x, w x = (u x:ℂ) ∧ 0 ≤ u x ∧ u x ≤ 1) (M : ℝ) (mo : 1 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ (θ : ℝ), 0 < θ → θ < 1 →
      (∀ a ∈ table, (1+θ)*a.1 - θ*a.2 ≤ (n:ℝ)-3-θ) →
      ∀ (B t : ℝ) (ht : 0 < t), 2 ≤ B → 2^(finrank ℚ K)*M < B → t^(finrank ℚ K) = B →
      (Function.support (cutoffProduct (m:=n) basis u t)).Finite →
      (∀ x : Vec (𝓞 K) n, cutoffProduct basis u t x ≠ 0 → ∀ i, integralWidth (x i:K) (M*B)) →
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)), P ∈ primeDyad K (B^(1-θ)) →
        ∀ (big : Q ∈ primeDyad K (B^(1+θ))), P ≠ Q → 2^(finrank ℚ K)*(M*B) < Q.absNorm →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ ≠ 1 → ∀ (F : Poly (𝓞 K ⧸ Q) n)
          (Z : Set (Vec (Alg (𝓞 K ⧸ Q)) n)), complexity Z b → codimAtLeast Z 2 →
          let red (x : Vec (𝓞 K) n) := Ideal.Quotient.mk Q ∘ x
          let S := {y | ¬geomGrid Z y}
          ∀ (f : Vec (𝓞 K) n →₀ ℝ) (H : Finset (Vec (𝓞 K) n)),
            (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
            (∀ h∈H, (finiteShiftPair f f h:ℂ) = ∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x *
              (centered F S (red x+red h)*centered F S (red x))) →
            ∀ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table d M →
            (∀ h∈H, ∀ l, ‖scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) (red h) l +
              scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) (red h) l‖ ≤ ‖V (Fin.append (red h) l)‖) →
            (∑ h∈H, |finiteShiftPair f f h|)/L^n ≤ C*B^((n:ℝ)-3-θ) := by
  obtain ⟨c,cp,use⟩ := fixedTable_kernelAverage budget K n d table basis w M mo
  obtain ⟨a,ap,deleted⟩ := codimTwo_oppositeDeletion K n b M mo
  let U := ((3:ℝ)^finrank ℚ K)^n * M^n
  have up : 0 ≤ U := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans mo) _)
  refine ⟨c+U*a,add_nonneg cp (mul_nonneg up ap.le),?_⟩
  intro θ tp ts exps B t ht two room vol finite outer L P Q small big distinct diameter
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nt F Z cx cod red S f H widths identity V tableV bound
  let k := 𝓞 K ⧸ Q
  let prod (h x : Vec k n) := centered F S (x+h)*centered F S x
  let missing (h x : Vec k n) := if appendMask S h x then 0 else (oppositePhysicalKernel F h x:ℂ)
  let G (h x : Vec k n) := prod h x + missing h x
  let phys (g : Vec k n → Vec k n → ℂ) (h : Vec (𝓞 K) n) :=
    ∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x * g (red h) (red x)
  have regular : (∑ h∈H, ‖phys G h‖)/L^n ≤ c*B^((n:ℝ)-3-θ) :=
    use θ tp ts exps B t ht two room vol P Q small big distinct ψ nt G H widths V tableV
      (fun h hh l ↦ (congrArg norm (centered_open_add_deletedOpposite_FT ψ nt F S (red h) l)).trans_le (bound h hh l))
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have deletion (h : Vec (𝓞 K) n) : ‖phys missing h‖ ≤ a*B^(n-2)/(Q.absNorm:ℝ) := by
    obtain ⟨supp,unit,ends⟩ := shiftProduct_cutoffEndpoints basis u w hw t ht (M*B) finite outer h
    exact deleted B one Q diameter F Z cx cod h _ supp unit ends
  have each (h) (hh : h∈H) : |finiteShiftPair f f h| ≤ ‖phys G h‖ + a*B^(n-2)/(Q.absNorm:ℝ) := by
    have summable (g : Vec k n → Vec k n → ℂ) : Summable (fun x : Vec (𝓞 K) n ↦
        shiftProduct basis w t ht h x * g (red h) (red x)) :=
      (numberFieldWeightPoisson basis Q big.1 ψ nt
        (fun i j ↦ scaledCorrelationWeight w t ht (basis.equivFun (h i) j)) (g (red h))).2.summable
    have sumEq : phys G h = phys prod h + phys missing h := by
      dsimp only [phys,G]
      simp_rw [mul_add]
      exact (summable prod).tsum_add (summable missing)
    have eq : (finiteShiftPair f f h:ℂ) = phys prod h := identity h hh
    calc _ = ‖(finiteShiftPair f f h:ℂ)‖ := by simp
         _ = ‖phys G h - phys missing h‖ := by rw [sumEq,eq,add_sub_cancel_right]
         _ ≤ _ := (norm_sub_le ..).trans (add_le_add le_rfl (deletion h))
  obtain ⟨_,loP,_,_,_,_⟩ := twoPrime_dyadic_scales bp small big distinct room
  have normP : 0 < (P.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le small.2.2.1
  have density := shiftPool_count (K:=K) n small.1 (mul_nonneg (zero_le_one.trans mo) bp.le)
    (one_le_mul_of_one_le_of_one_le mo (Real.one_le_rpow one tp.le))
    (show M*B/P.absNorm ≤ M*L by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀ normP).mpr (by simpa [mul_comm] using loP)) (zero_le_one.trans mo))
  have inPool : (H:Set _) ⊆ shiftPool n P (M*B) := fun h hh ↦
    ⟨fun i ↦ (widths h hh i).1,fun i ↦ (widths h hh i).2.1,fun i ↦ (widths h hh i).2.2⟩
  have card : (H.card:ℝ) ≤ U*L^n := by
    have count := (Nat.cast_le (α:=ℝ)).mpr (Set.ncard_le_ncard inPool density.1)
    rw [Set.ncard_coe_finset] at count
    exact (count.trans density.2).trans_eq (by dsimp only [U]; rw [mul_pow,mul_assoc])
  have scale : a*B^(n-2)/(Q.absNorm:ℝ) ≤ a*B^((n:ℝ)-3-θ) := by
    have power : B^(n-2:ℕ)/B^(1+θ) = B^((n:ℝ)-3-θ) := by
      rw [←Real.rpow_natCast,←Real.rpow_sub bp,Nat.cast_sub hn,Nat.cast_ofNat]
      ring_nf
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left _ ap.le).trans_eq (congrArg (a*·) power)
    exact div_le_div_of_nonneg_left (pow_nonneg bp.le _) (Real.rpow_pos_of_pos bp _) big.2.2.1
  have extra : (H.card:ℝ)*(a*B^(n-2)/Q.absNorm)/L^n ≤ U*a*B^((n:ℝ)-3-θ) := by
    apply (div_le_iff₀ (pow_pos lp _)).mpr
    exact (mul_le_mul card scale (by positivity) (mul_nonneg up (pow_nonneg lp.le _))).trans_eq (by ring)
  have join := div_le_div_of_nonneg_right (Finset.sum_le_sum each) (pow_nonneg lp.le n)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_div] at join
  exact (join.trans (add_le_add regular extra)).trans_eq (add_mul ..).symm

end DimensionGrowth
