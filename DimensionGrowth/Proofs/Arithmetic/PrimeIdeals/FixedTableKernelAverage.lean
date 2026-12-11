/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Completion of a joint residue kernel on the original displacements
and dual lattice of a number field, at any admissible scale. -/

public noncomputable section
open NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- A fixed displacement-frequency table controls the mean over the prescribed
original shifts. The residue kernel may vary with the shift. -/
theorem fixedTable_kernelAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n d : ℕ) (table : List (ℝ × ℕ))
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ))
    (M : ℝ) (mo : 1≤M) :
    ∃ C ≥ (0:ℝ), ∀ (θ : ℝ), 0<θ → θ<1 →
      (∀ a∈table,(1+θ)*a.1-θ*a.2≤(n:ℝ)-3-θ) →
      ∀ (B t : ℝ) (ht : 0<t), 2≤B → 2^(finrank ℚ K)*M<B → t^(finrank ℚ K)=B →
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))), P≠Q →
        letI : Q.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field Q
        ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∀ (G : Vec (𝓞 K ⧸ Q) n → Vec (𝓞 K ⧸ Q) n → ℂ),
          let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk Q ∘ x
          ∀ (H : Finset (Vec (𝓞 K) n)), (∀ h∈H,∀ i,h i∈P ∧ integralWidth (h i:K) (M*B)) →
          ∀ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table d M →
            (∀ h∈H,∀ l,‖singleFT ψ (G (red h)) l‖≤‖V (Fin.append (red h) l)‖) →
            (∑ h∈H, ‖∑' x : Vec (𝓞 K) n, shiftProduct b w t ht h x * G (red h) (red x)‖)/L^n≤C*B^((n:ℝ)-3-θ) := by
  let I := ↥table.toFinset
  choose c cp estimate using fun a : I ↦ budget K n d b w M a.val.1 mo
  refine ⟨∑ a,c a,Finset.sum_nonneg (fun a _ ↦ cp a),?_⟩
  intro θ tp to' exps B t ht two room vol L P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nt G red H shifts V ⟨S,loci,cover⟩ dominates
  have bp : 0<B := by linarith
  obtain ⟨cop,width,_,lo,hi,apart⟩ := twoPrime_dyadic_scales bp small big distinct room
  let k := 𝓞 K ⧸ Q
  let Z := H × Vec (dualIdeal Q) n
  let point (z : Z) := poissonResidue Q big.1 ψ (AddChar.IsPrimitive.of_ne_one nt) z.1.val z.2
  let coeff (z : Z) := ‖normalizedPoissonWeight b w Q L t ht z.1.val z.2‖
  choose row mem inside amplitude using cover
  let pick (y : Vec k (n+n)) : I := ⟨row y,List.mem_toFinset.mpr (mem y)⟩
  let component (a : I) (y : Vec k (n+n)) := if pick y=a then V y else 0
  let mass (a : I) (z : Z) := coeff z*‖component a (point z)‖
  have card : residueSize k=(Q.absNorm:ℝ) := by
    change (Fintype.card (𝓞 K ⧸ Q):ℝ)=(Q.absNorm:ℝ)
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have each (a : I) : Summable (mass a) ∧ (∑' z,mass a z)≤c a*B^((n:ℝ)-3-θ) := by
    have listed := List.mem_toFinset.mp a.2
    have supp (y) (hy : ¬geomGrid (S a.val) y) : component a y=0 := by
      apply ite_eq_right
      exact fun eq ↦ hy (congrArg Subtype.val eq ▸ inside y)
    have bound (y) : ‖component a y‖≤M*(Q.absNorm:ℝ)^a.val.1 := by
      by_cases yes : pick y=a
      · rw [show component a y=V y from ite_eq_left yes,←card,←yes]
        exact amplitude y
      · rw [show component a y=0 from ite_eq_right yes,norm_zero]
        exact mul_nonneg (zero_le_one.trans mo) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨hs,_,count⟩ := estimate a B θ t ht two tp to' vol P Q big.1 small.1 cop width lo hi apart
      ψ nt H shifts (S a.val) a.val.2 (component a) (loci _ listed).1 (loci _ listed).2 supp bound
    exact ⟨hs,count (exps _ listed)⟩
  obtain ⟨summable,completion⟩ := shiftKernelAverage_le_poissonMass b w Q big.1 ψ nt G H L t (Real.rpow_pos_of_pos bp _) ht
  apply completion.trans
  have joint (z : Z) :
      coeff z*‖singleFT ψ (G (front (point z))) (back (point z))‖ ≤ ∑ a : I,mass a z := by
    rw [Finset.sum_eq_single (pick (point z))]
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [show component (pick (point z)) (point z)=V (point z) from ite_eq_left rfl]
      let l (i : Fin n) := traceFrequency Q big.1 ψ (AddChar.IsPrimitive.of_ne_one nt) (z.2 i) (z.2 i).property
      have repr : point z=Fin.append (red z.1.val) l := rfl
      have hd : front (point z)=red z.1.val := repr ▸ funext (Fin.append_left (red z.1.val) l)
      have tl : back (point z)=l := repr ▸ funext (Fin.append_right (red z.1.val) l)
      rw [hd,tl,repr]
      exact dominates z.1.val z.1.property l
    · intro a _ ne
      simp [mass,component,ne.symm]
    · simp
  have upper : Summable (fun z ↦ ∑ a : I,mass a z) := summable_sum (fun a _ ↦ (each a).1)
  refine (summable.tsum_le_tsum joint upper).trans ?_
  rw [Summable.tsum_finsetSum (fun a _ ↦ (each a).1),Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ ↦ (each a).2

end DimensionGrowth
