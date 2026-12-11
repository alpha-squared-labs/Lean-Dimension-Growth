/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Poisson
public import DimensionGrowth.Statements.FiniteModels
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ProductPoisson
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The absolute Poisson contribution of an entire fifth-scale table,
on the original displacement and trace-dual lattices. The uniform constant
is chosen before the two ideals, the residue field and the row table. -/

public noncomputable section
open NumberField
open scoped SchwartzMap Classical
namespace DimensionGrowth

theorem fifthScalePoissonBudget (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n c : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 1≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (B t : ℝ) (ht : 0<t), 2≤B → t^(Module.finrank ℚ K)=B →
      let L := B^((1:ℝ)/5)
      ∀ (P Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q≠⊥),
        P≠⊥ → IsCoprime P Q → B≤(P.absNorm:ℝ)*L → B*L≤(Q.absNorm:ℝ) → (Q.absNorm:ℝ)≤2*B*L →
        2^(Module.finrank ℚ K)*(M*B)<(P.absNorm:ℝ)*Q.absNorm →
        letI := Ideal.Quotient.field Q
        ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ≠1) (H : Finset (Vec (𝓞 K) n)),
          (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
          ∀ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, fitsFifth V M c →
            let term := fun z : H × Vec (dualIdeal Q) n ↦
              normalizedPoissonWeight b w Q L t ht z.1.val z.2 *
                V (poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2)
            Summable (fun z ↦ ‖term z‖) ∧
              (∑' z, ‖term z‖)≤C*B^((n:ℝ)-16/5) := by
  classical
  let I := Fin (2*n+1)
  let β (j : I) := (5*(n:ℝ)-16+(j.val:ℝ))/6
  choose A positive byRow using fun j : I ↦ budget K n c b w M (β j) hM
  let D := ∑ j : I, A j
  have dpos : 0≤D := Finset.sum_nonneg fun j _ ↦ positive j
  refine ⟨c*D,mul_nonneg (Nat.cast_nonneg _) dpos,?_⟩
  intro B t ht hB vol L P Q _ _ hQ hP primes small large upper apart
  let _ := Ideal.Quotient.field Q
  intro ψ hψ H box V table term
  obtain ⟨rows,count,exponent,S,loci,cover⟩ := table
  choose pick listed inside size using cover
  let R := rows.toFinset.filter (fun a ↦ ∃ x, pick x=a)
  have active (x) : pick x∈R := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (listed x),x,rfl⟩
  let k := 𝓞 K ⧸ Q
  have normCard : residueSize k=(Q.absNorm:ℝ) := by
    change (Fintype.card (𝓞 K ⧸ Q):ℝ)=(Q.absNorm:ℝ)
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have qOne : 1≤(Q.absNorm:ℝ) := by
    rw [←normCard,residueSize]
    exact_mod_cast Fintype.card_pos (α:=k)
  let Z := H × Vec (dualIdeal Q) n
  let red (z : Z) := poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2
  let coeff (z : Z) := normalizedPoissonWeight b w Q L t ht z.1.val z.2
  let branch (a : ℝ × ℕ) (x : Vec k (n+n)) := if pick x=a then V x else 0
  let mass (a : ℝ × ℕ) (z : Z) := ‖coeff z‖*‖branch a (red z)‖
  have bpos : 0<B := by linarith
  have bpow : 0≤B^((n:ℝ)-16/5) := Real.rpow_nonneg bpos.le _
  have each (a : ℝ × ℕ) (ha : a∈R) : Summable (mass a) ∧ (∑' z, mass a z)≤D*B^((n:ℝ)-16/5) := by
    obtain ⟨inList,⟨x,hx⟩⟩ := Finset.mem_filter.mp ha
    have mem := List.mem_toFinset.mp inList
    obtain ⟨complex,codim⟩ := loci a mem
    have nonempty : (S a).Nonempty := ⟨_,hx ▸ inside x⟩
    have cap := (codim.resolve_left nonempty.ne_empty).1
    let j : I := ⟨a.2,by omega⟩
    have expBound := exponent a mem
    have freq : a.1≤β j := by dsimp [β,j]; linarith
    have sup (y) (off : ¬geomGrid (S a) y) : branch a y=0 := by
      have miss : pick y≠a := fun eq ↦ off (eq ▸ inside y)
      exact ite_eq_right miss
    have amp (y) : ‖branch a y‖≤M*(Q.absNorm:ℝ)^(β j) := by
      by_cases on : pick y=a
      · rw [show branch a y=V y from ite_eq_left on]
        have atY := size y
        rw [on,normCard] at atY
        exact atY.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qOne freq) (by linarith))
      · rw [show branch a y=0 from ite_eq_right on,norm_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have bound := byRow j B (1/5) t ht hB (by norm_num) (by norm_num) vol P Q hQ hP primes small
      large upper apart ψ hψ H box (S a) a.2 (branch a) complex codim sup amp
    have test : (1+(1:ℝ)/5)*β j-(1/5)*a.2≤(n:ℝ)-3-1/5 := by dsimp [β,j]; linarith
    have result : (∑' z, mass a z) ≤ A j*B^((n:ℝ)-16/5) := by
      simpa only [show (n:ℝ)-3-1/5=(n:ℝ)-16/5 by ring] using bound.2.2 test
    have sumCap : A j≤D := Finset.single_le_sum (fun j _ ↦ positive j) (Finset.mem_univ j)
    exact ⟨bound.1,result.trans (mul_le_mul_of_nonneg_right sumCap bpow)⟩
  have split : (fun z ↦ ‖term z‖)=fun z ↦ ∑ a ∈ R, mass a z := by
    funext z
    rw [Finset.sum_eq_single_of_mem (pick (red z)) (active (red z))]
    · simp only [term,mass,branch,ite_true,norm_mul,red,coeff]
    · intro a _ ne
      simp only [mass,branch,ite_eq_right ne.symm,norm_zero,mul_zero]
  rw [split]
  refine ⟨summable_sum (fun a ha ↦ (each a ha).1),?_⟩
  rw [Summable.tsum_finsetSum (fun a ha ↦ (each a ha).1)]
  have len : R.card≤c := (Finset.card_filter_le ..).trans (rows.toFinset_card_le.trans count)
  calc
    _ ≤ ∑ _a ∈ R, D*B^((n:ℝ)-16/5) := Finset.sum_le_sum fun a ha ↦ (each a ha).2
    _ = (R.card:ℝ)*(D*B^((n:ℝ)-16/5)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ c*(D*B^((n:ℝ)-16/5)) := mul_le_mul_of_nonneg_right (by exact_mod_cast len) (mul_nonneg dpos bpow)
    _ = _ := (mul_assoc ..).symm

/-- Fifth-scale completion for a joint residue kernel on the actual shifts. -/
theorem fifthScaleKernelAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n c : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 1≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (B t : ℝ) (ht : 0<t), 2≤B → t^(Module.finrank ℚ K)=B →
      let L := B^((1:ℝ)/5)
      ∀ (P Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (_hQ : Q≠⊥),
        P≠⊥ → IsCoprime P Q → B≤(P.absNorm:ℝ)*L → B*L≤(Q.absNorm:ℝ) → (Q.absNorm:ℝ)≤2*B*L →
        2^(Module.finrank ℚ K)*(M*B)<(P.absNorm:ℝ)*Q.absNorm →
        letI := Ideal.Quotient.field Q
        ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → ∀ H : Finset (Vec (𝓞 K) n),
          (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
          ∀ (g : Vec (𝓞 K ⧸ Q) n → Vec (𝓞 K ⧸ Q) n → ℂ) (V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ), fitsFifth V M c →
            let red := fun h : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (h i)
            (∀ h∈H, ∀ l, ‖singleFT ψ (g (red h)) l‖≤‖V (Fin.append (red h) l)‖) →
            let corr := fun h : Vec (𝓞 K) n ↦ ∑' x : Vec (𝓞 K) n,
              (∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)) *
                g (red h) (red x)
            (∑ h∈H, ‖corr h‖)/L^n≤C*B^((n:ℝ)-16/5) := by
  obtain ⟨C,pos,estimate⟩ := fifthScalePoissonBudget budget K n c b w M hM
  refine ⟨C,pos,?_⟩
  intro B t ht hB vol L P Q _ _ hQ hP primes small large upper apart
  let _ := Ideal.Quotient.field Q
  intro ψ hψ H box g V table red on corr
  have hL : 0<L := Real.rpow_pos_of_pos (by linarith) _
  have original := shiftKernelAverage_le_poissonMass b w Q hQ ψ hψ g H L t hL ht
  have target := estimate B t ht hB vol P Q hQ hP primes small large upper apart ψ hψ H box V table
  simp only [norm_mul] at target
  apply original.2.trans ((original.1.tsum_le_tsum ?_ target.1).trans target.2)
  intro z
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let l (i : Fin n) := traceFrequency Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) (z.2 i) (z.2 i).property
  have pair : poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2 =
      Fin.append (red z.1.val) l := rfl
  have left (a q : Vec (𝓞 K ⧸ Q) n) : front (Fin.append a q) = a := funext (Fin.append_left a q)
  have right (a q : Vec (𝓞 K ⧸ Q) n) : back (Fin.append a q) = q := funext (Fin.append_right a q)
  simpa only [pair,left,right] using (show ‖singleFT ψ (g (red z.1.val)) l‖ ≤
    ‖V (poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2)‖ from
    pair ▸ on z.1.val z.1.property l)

/-- The normalized physical average over these actual displacements
obeys the same bound whenever its finite transform is majorized there
by a fifth-scale table. The majorization is imposed only on H. -/
theorem fifthScaleCorrelationAverage (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n c : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (M : ℝ) (hM : 1≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ (B t : ℝ) (ht : 0<t), 2≤B → t^(Module.finrank ℚ K)=B →
      let L := B^((1:ℝ)/5)
      ∀ (P Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (_hQ : Q≠⊥),
        P≠⊥ → IsCoprime P Q → B≤(P.absNorm:ℝ)*L → B*L≤(Q.absNorm:ℝ) → (Q.absNorm:ℝ)≤2*B*L →
        2^(Module.finrank ℚ K)*(M*B)<(P.absNorm:ℝ)*Q.absNorm →
        letI := Ideal.Quotient.field Q
        ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → ∀ H : Finset (Vec (𝓞 K) n),
          (∀ h∈H, ∀ i, h i∈P ∧ integralWidth (h i:K) (M*B)) →
          ∀ (g : Vec (𝓞 K ⧸ Q) n → ℂ) (V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ), fitsFifth V M c →
            let red := fun h : Vec (𝓞 K) n ↦ fun i ↦ Ideal.Quotient.mk Q (h i)
            (∀ h∈H, ∀ l, ‖correlationFT ψ g (red h) l‖≤‖V (Fin.append (red h) l)‖) →
            let corr := fun h : Vec (𝓞 K) n ↦ ∑' x : Vec (𝓞 K) n,
              (∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)) *
                (g (red x+red h)*g (red x))
            (∑ h∈H, ‖corr h‖)/L^n≤C*B^((n:ℝ)-16/5) := by
  obtain ⟨C,pos,kernel⟩ := fifthScaleKernelAverage budget K n c b w M hM
  refine ⟨C,pos,?_⟩
  intro B t ht hB vol L P Q _ _ hQ hP primes small large upper apart
  let _ := Ideal.Quotient.field Q
  intro ψ hψ H shifts g V table red on
  exact kernel B t ht hB vol P Q hQ hP primes small large upper apart ψ hψ H shifts
    (fun h x ↦ g (x+h)*g x) V table on

end DimensionGrowth
