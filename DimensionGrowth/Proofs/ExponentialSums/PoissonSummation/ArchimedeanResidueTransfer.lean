/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ArchimedeanBoxSchwartz
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.FiniteBoxCharacterExtension
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueCharacterBoxes
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.SchwartzCorrelationTransfer

/-! The archimedean weight of the polar pencil estimates in singular codimension four can be
retained in a finite lattice sum by estimating ordinary additive twists over the same large
residue field. The transfer costs a constant at any fixed box width. -/

public noncomputable section
open NumberField NumberField.mixedEmbedding Module
open scoped Classical SchwartzMap RealInnerProductSpace
namespace DimensionGrowth

/-- Uniform control of all residue-field linear twists on a physical box
implies the same bound for the very same coefficients with the original
two archimedean endpoint weights inserted. The points may lie on any subset
of that box. The constants are independent of the field characteristic,
height, endpoint separation, sampled set and coefficients. -/
theorem archimedeanBoxCorrelation_of_finiteTwists (K : Type) [Field K] [NumberField K]
    (n : ℕ) {P : ℝ} (po : 1≤P) :
    ∃ C>0, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (J : Ideal (𝓞 K)) (big : J∈primeDyad K (B^(6/5:ℝ))),
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
      ∀ {ι : Type*} (T : Finset ι) (x : ι → Vec (𝓞 K) n) (g : ι → ℂ) (h : Vec (𝓞 K) n)
        {M : ℝ}, 0≤M → (∀ j∈T,∀ i,integralWidth (x j i:K) (P*B)) →
        (∀ l, ‖∑ j∈T, ψ (dot l (Ideal.Quotient.mk J ∘ x j))*g j‖≤M) →
        ‖∑ j∈T,(boxWeight B (x j+h):ℂ)*(boxWeight B (x j):ℂ)*g j‖≤C*M := by
  let d := finrank ℚ K
  let b := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  let V := Vec (mixedSpace K) n
  let E := EuclideanSpace ℝ (Fin (finrank ℝ V))
  let e : E ≃L[ℝ] V := ((WithLp.linearEquiv 2 ℝ _).trans (finBasis ℝ V).equivFun.symm).toContinuousLinearEquiv
  let embed : Vec (𝓞 K) n →+ E :=
    {toFun x := e.symm (fun i ↦ mixedEmbedding K (x i:K))
     map_zero' := by simp;rfl
     map_add' x y := by
       rw [←map_add e.symm]
       congr 1
       funext i
       simp
       rfl}
  let w := archimedeanBoxSchwartz e
  obtain ⟨U,up,transfer⟩ := schwartzCorrelation_modulatedSum w 0
  obtain ⟨B₁,boxes⟩ := residueCharacterBoxes K n b po
  let W := (1+(2:ℝ)^(d*n))/2
  have wp : 0<W := by dsimp only [W];positivity
  refine ⟨U*W,mul_pos up wp,max 1 B₁,?_⟩
  intro B high J big
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nontriv ι T x g h M mnon narrow twists
  have bp := zero_lt_one.trans_le ((le_max_left ..).trans high)
  let t := B^(1/(d:ℝ))
  let x' (j : ι) := t⁻¹ • embed (x j)
  let h' := t⁻¹ • embed h
  let ρ : Vec (𝓞 K) n →+ Vec (𝓞 K ⧸ J) n :=
    {toFun x := Ideal.Quotient.mk J ∘ x
     map_zero' := by funext i;simp
     map_add' x y := by funext i;simp}
  obtain ⟨A,D,positive,ratio,Ainj,Dinj,room⟩ := boxes B ((le_max_right ..).trans high) J big
  have cost : (1+(A.card:ℝ)/D.card)/2≤W := by
    have dp : 0<(D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr positive)
    have cap : (A.card:ℝ)/D.card≤2^(d*n) := (div_le_iff₀ dp).mpr (by exact_mod_cast ratio)
    dsimp only [W]
    linarith
  have weighted := transfer T x' g h' (M:=W*M) (mul_nonneg wp.le mnon) (by
    intro ξ
    let χ (y : Vec (𝓞 K) n) : ℂ := Real.fourierChar ⟪ξ,t⁻¹ • embed y⟫
    have unit (y : Vec (𝓞 K) n) : ‖χ y‖=1 := by simp [χ]
    have add (y z : Vec (𝓞 K) n) : χ (y+z)=χ y*χ z := by
      simp [χ,map_add,smul_add,inner_add_right,AddChar.map_add_eq_mul]
    obtain ⟨c,small,extend⟩ := finiteBox_characterExtension ψ nontriv ρ χ unit add
      A D Ainj Dinj positive
    have expand (j : ι) (hj : j∈T) : χ (x j)=∑ l,c l*ψ (dot l (ρ (x j))) :=
      (extend _ (room _ (narrow j hj))).symm
    change ‖∑ j∈T,χ (x j)*g j‖≤_
    rw [pow_zero,mul_one]
    calc
      _ = ‖∑ l,c l*∑ j∈T,ψ (dot l (ρ (x j)))*g j‖ := by
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [expand j hj,Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ mul_assoc ..
      _ ≤ ∑ l,‖c l‖*M := (norm_sum_le ..).trans (Finset.sum_le_sum fun l _ ↦ by
        rw [norm_mul];exact mul_le_mul_of_nonneg_left (twists l) (norm_nonneg _))
      _ ≤ W*M := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (small.trans cost) mnon)
  have value (y) : w (t⁻¹ • embed y)=(boxWeight B y:ℂ) :=
    archimedeanBoxSchwartz_lattice e y bp
  have first (j) : x' j+h'=t⁻¹ • embed (x j+h) := by rw [map_add,smul_add]
  simpa only [first,x',value,mul_assoc] using weighted

end DimensionGrowth
