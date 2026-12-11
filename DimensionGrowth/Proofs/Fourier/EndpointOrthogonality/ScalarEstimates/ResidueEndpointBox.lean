/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionError

/-! An endpoint complement of codimension at least two is discarded
directly on the integral grid in the eight-variable endpoint estimates. The large ideal need
only have norm greater than the diameter of one coordinate. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Integral representatives reducing into an arbitrary geometric
constructible set of dimension at most e. The field, ambient dimension,
complexity and enlargement fix a common constant for all the sets and ideals. -/
theorem residueConstructible_box (K : Type) [Field K] [NumberField K] (n b : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ), ∀ B≥(1:ℝ), ∀ (J : Ideal (𝓞 K)) [J.IsMaximal],
      (2:ℝ)^finrank ℚ K*(A*B)<J.absNorm → letI := Ideal.Quotient.field J
      ∀ (S : Set (Vec (Alg (𝓞 K ⧸ J)) n)) (e : ℕ), e≤n → complexity S b → dimAtMost S e →
      CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (A*B)) ∧ geomGrid S (Ideal.Quotient.mk J ∘ x)}
        (C*B^e) := by
  obtain ⟨c,grid⟩ := constructibleGrid_bound b n
  let D := (3:ℝ)^finrank ℚ K*A
  have d1 : 1≤D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ao
  let C := max 1 c
  have cp : 0<C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C*D^n,mul_pos cp (pow_pos (zero_lt_one.trans_le d1) _),?_⟩
  intro B one J _ diameter
  let := Ideal.Quotient.field J
  intro S e fits cx dim
  let k := 𝓞 K ⧸ J
  let ι := algebraMap k (Alg k)
  let ρ := ι.comp (Ideal.Quotient.mk J)
  let z (x : Vec (𝓞 K) n) := ρ ∘ x
  have width := one_le_mul_of_one_le_of_one_le ao one
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) (A*B)} (D*B) := by
    simpa [D,max_eq_right width,←mul_assoc] using
      idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (A*B) (zero_le_one.trans width)
  let T := side.1.toFinset
  let L := max 1 T.card
  let G : Fin n → Finset (Alg k) := fun _ ↦ T.image ρ
  have size : (L:ℝ)≤D*B := by
    change ((max 1 T.card:ℕ):ℝ)≤D*B
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le d1 one) (by simpa [T,←Set.ncard_eq_toFinset_card] using side.2)
  have count := grid (Alg k) S G e L (le_max_left ..) cx dim
    (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  let X := {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (A*B)) ∧ z x∈S}
  have maps : Set.MapsTo z X (S ∩ gridSet G) := fun x hx ↦ ⟨hx.2,fun i ↦
    Finset.mem_image_of_mem ρ (side.1.mem_toFinset.mpr (hx.1 i))⟩
  have inj : Set.InjOn z X := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0 (zero_le_one.trans width)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using diameter)
    · exact ⟨Submodule.mem_top,hx.1 i⟩
    · exact ⟨Submodule.mem_top,hy.1 i⟩
    · exact ι.injective (congrFun eq i)
  refine ⟨Set.Finite.of_injOn maps inj count.1,((Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn z maps inj count.1)).trans count.2).trans ?_⟩
  calc c*(L:ℝ)^e ≤ C*(D*B)^e := mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (by positivity) size _)
         (by positivity) cp.le
       _ ≤ C*D^n*B^e := by rw [mul_pow,←mul_assoc]; gcongr

/-- Removing both endpoint restrictions from the opposite-scalar sum
costs at most C B^(n−2)/Norm(J) at every displacement, including zero.
This holds for a geometric complement of bounded complexity. -/
theorem codimTwo_oppositeDeletion (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ), ∀ B≥(1:ℝ), ∀ (J : Ideal (𝓞 K)) [J.IsMaximal],
      (2:ℝ)^finrank ℚ K*(A*B)<J.absNorm → letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (F : Poly (𝓞 K ⧸ J) n) (Z : Set (Vec (Alg (𝓞 K ⧸ J)) n)),
      complexity Z b → codimAtLeast Z 2 → ∀ (h : Vec (𝓞 K) n) (W : Vec (𝓞 K) n → ℂ),
      (Function.support W).Finite → (∀ x, ‖W x‖≤1) →
      (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
      let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
      let O := {y | ¬geomGrid Z y}
      ‖∑' x : Vec (𝓞 K) n, W x*(if appendMask O (red h) (red x) then 0
        else (oppositePhysicalKernel F (red h) (red x):ℂ))‖ ≤ C*B^(n-2)/(J.absNorm:ℝ) := by
  obtain ⟨c,cp,count⟩ := residueConstructible_box K n b A ao
  refine ⟨2*c,by positivity,?_⟩
  intro B one J _ diam
  let := Ideal.Quotient.field J
  intro _ F Z cx cod h W finite unit endpoints red O
  have dim : dimAtMost Z (n-2:ℕ) := by
    rcases cod with empty | ⟨_,bound⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ bound
  let E := {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (A*B)) ∧ geomGrid Z (red x)}
  let T := finite.toFinset.filter (fun x ↦ ¬appendMask O (red h) (red x))
  let q : ℝ := J.absNorm
  have card : (Fintype.card (𝓞 K ⧸ J):ℝ)=q := by rw [show q=(J.absNorm:ℝ) from rfl,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have qo : 1≤q := card ▸ (by exact_mod_cast Fintype.card_pos (α:=𝓞 K ⧸ J) : 1≤(Fintype.card (𝓞 K ⧸ J):ℝ))
  have inv0 := inv_nonneg.mpr (zero_le_one.trans qo)
  have small : q⁻¹^2≤q⁻¹ := by simpa [sq] using mul_le_of_le_one_left inv0 (inv_le_one_of_one_le₀ qo)
  have estimate := count B one J diam Z (n-2) (Nat.sub_le ..) cx dim
  have total : (T.card:ℝ) ≤ 2*(c*B^(n-2)) := by
    apply twoEnds_card T h E E estimate estimate
    intro x hx
    obtain ⟨inW,out⟩ := Finset.mem_filter.mp hx
    have ends := endpoints x (finite.mem_toFinset.mp inW)
    have add : red (x+h)=red x+red h := funext fun i ↦ (Ideal.Quotient.mk J).map_add .. 
    rcases not_and_or.mp out with left|right
    · exact Or.inl ⟨fun i ↦ (ends i).1,not_not.mp left⟩
    · exact Or.inr ⟨fun i ↦ (ends i).2,add ▸ not_not.mp right⟩
  let f x := W x*(if appendMask O (red h) (red x) then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))
  have off (x) (away : x∉T) : f x=0 := by
    by_cases nz : W x≠0
    · have keep : appendMask O (red h) (red x) :=
        of_not_not fun no ↦ away (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr nz,no⟩)
      simp [f,keep]
    · simp [f,not_ne_iff.mp nz]
  calc _ = ‖∑ x∈T,f x‖ := congrArg norm (tsum_eq_sum off)
       _ ≤ ∑ x∈T, ‖f x‖ := norm_sum_le ..
       _ ≤ ∑ _∈T, q⁻¹ := Finset.sum_le_sum fun x hx ↦ by
         simp only [f,(Finset.mem_filter.mp hx).2,ite_false,norm_mul,Complex.norm_real,Real.norm_eq_abs]
         apply (mul_le_of_le_one_left (abs_nonneg _) (unit x)).trans
         rw [oppositePhysicalKernel,card,abs_le]
         split <;> constructor <;> linarith [sq_nonneg q⁻¹]
       _ ≤ 2*c*B^(n-2)/q := by
         simpa only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_assoc] using
           (mul_le_mul_of_nonneg_right total inv0)

end DimensionGrowth
