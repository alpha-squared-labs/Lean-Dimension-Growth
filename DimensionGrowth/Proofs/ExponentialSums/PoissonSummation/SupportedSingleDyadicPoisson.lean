/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FixedShiftPolarPoisson
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Poisson completion of a single transform with a prescribed geometric
frequency support on the original number-field lattice at any short scale. -/
public noncomputable section
open Module NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- A Fourier support of codimension j saves j factors of the short scale.
Fixing the zero displacement adds n equations before Poisson completion. -/
theorem supportedSingle_dyadicPoisson (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n j β : ℕ) (θ : ℝ) (tp : 0<θ) (to' : θ<1)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (M : ℝ) (mo : 1≤M) :
    ∃ U ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(1-θ)) → ∀ (big : Q∈primeDyad K (B^(1+θ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
      ∀ (g : Vec (𝓞 K ⧸ Q) n → ℂ) (S : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
      complexity S (n+(n+1)+1) → codimAtLeast S j →
      (∀ l, (¬geomGrid S l → singleFT ψ g l=0) ∧ ‖singleFT ψ g l‖≤M*residueSize (𝓞 K ⧸ Q)^β) →
      ‖∑' x,shiftProduct b w t ht 0 x*g ((Ideal.Quotient.mk Q) ∘ x)‖ ≤
        U*(Q.absNorm:ℝ)^β/(B^θ)^j := by
  obtain ⟨d,geom⟩ := fixedShiftFrequency_supports n (n+(n+1)+1)
  obtain ⟨U,up,complete⟩ := budget K n d b w M β mo
  let T := (2:ℝ)^finrank ℚ K*M
  refine ⟨U,up,max 2 (T+1),?_⟩
  intro B high t ht vol P Q small big dis
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nt g S cx cod localBound
  have two : 2≤B := (le_max_left ..).trans high
  have bp : 0<B := by linarith
  obtain ⟨cop,scale,_,low,upper,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=θ) bp
    small big dis ((lt_add_one T).trans_le ((le_max_right ..).trans high))
  let k := 𝓞 K ⧸ Q
  let L := B^θ
  let H : Finset (Vec (𝓞 K) n) := {0}
  let Z := (Fin.append (0 : Vec (Alg k) n)) '' S
  obtain ⟨cz,dz⟩ := geom (Alg k) 0 S j cx cod
  let F (z : Vec k (n+n)) := if front z=0 then singleFT ψ g (back z) else 0
  have card : residueSize (𝓞 K ⧸ Q)=(Q.absNorm:ℝ) := by
    change (Fintype.card (𝓞 K ⧸ Q):ℝ)=(Q.absNorm:ℝ)
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have loc (z : Vec k (n+n)) (off : ¬geomGrid Z z) : F z=0 := by
    dsimp only [F]
    split
    swap
    · rfl
    rename_i first
    apply (localBound _).1
    intro mem
    apply off
    refine ⟨_,mem,?_⟩
    have axis : extendVec (algebraMap k (Alg k)) (front (n:=n) z)=0 := by rw [first];ext;simp [extendVec]
    rw [←axis]
    funext i
    cases i using Fin.addCases <;> simp [front,back,extendVec,k,-Fin.natAdd_eq_addNat]
  have amplitude (z : Vec k (n+n)) : ‖F z‖≤M*(Q.absNorm:ℝ)^(β:ℝ) := by
    rw [Real.rpow_natCast]
    dsimp only [F]
    split
    · simpa only [card] using (localBound (back z)).2
    · rw [norm_zero]; exact mul_nonneg (zero_le_one.trans mo) (pow_nonneg (Nat.cast_nonneg _) _)
  have width (h) (mem : h∈H) (i : Fin n) : h i∈P ∧ integralWidth (h i:K) (M*B) := by
    obtain rfl := Finset.mem_singleton.mp mem
    exact ⟨P.zero_mem, isIntegral_zero, fun v ↦ by simp [finrank_pos.ne',mul_nonneg (zero_le_one.trans mo) bp.le]⟩
  let ρ (z : H × Vec (dualIdeal Q) n) := poissonResidue Q big.1 ψ (AddChar.IsPrimitive.of_ne_one nt) z.1.val z.2
  have first (z : H × Vec (dualIdeal Q) n) : front (ρ z)=0 := by
    have zero := Finset.mem_singleton.mp z.1.property
    funext i
    simp [ρ,poissonResidue,front,zero]
  have normed := (complete B θ t ht two tp to' vol P Q big.1 small.1 cop
    scale low upper apart ψ nt H width Z (n+j) F cz dz loc amplitude).2.1
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have physical := (shiftKernelAverage_le_poissonMass b w Q big.1 ψ nt (fun _ ↦ g) H L t lp ht).2
  have bound : ‖∑' x,shiftProduct b w t ht 0 x*g ((Ideal.Quotient.mk Q) ∘ x)‖/L^n ≤
      U*(Q.absNorm:ℝ)^(β:ℝ)*L^(-((n+j:ℕ):ℤ)) := by
    apply le_trans _ normed
    simpa only [F,show ∀ z : H × Vec (dualIdeal Q) n, front (ρ z)=0 from first,ite_true,
      H,Finset.sum_singleton,shiftProduct,Function.comp_def,ρ] using physical
  rw [Real.rpow_natCast,Nat.cast_add,neg_add_rev,zpow_add₀ lp.ne',zpow_neg L (j:ℤ),
    zpow_neg L (n:ℤ),zpow_natCast,zpow_natCast] at bound
  apply (div_le_div_iff_of_pos_right (pow_pos lp n)).mp
  change _ / L^n ≤ (U*(Q.absNorm:ℝ)^β/L^j)/L^n
  simpa only [div_eq_mul_inv,mul_assoc] using bound

end DimensionGrowth
