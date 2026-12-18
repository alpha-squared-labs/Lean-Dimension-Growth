/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularPivot
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.TangentResidueScale
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverLocalJets
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import Mathlib.Tactic

/-! Fix one large prime ideal. An inverse-ideal multiplier suffices for reducing any
power of it. The shear coefficient is rounded after multiplication, so there is no
need to choose a balanced principal generator. -/
public noncomputable section
open NumberField Module
open scoped nonZeroDivisors Classical
namespace DimensionGrowth.SharpBox

theorem roundInteger (K : Type) [Field K] [NumberField K] :
    ∃ H ≥ (1:ℝ), ∀ x : K, ∃ y : 𝓞 K, ∀ v : InfinitePlace K, v (x-y) ≤ H := by
  obtain ⟨H,hH,lifts⟩ := boundedRationalModulusResidues K
  refine ⟨H,hH,?_⟩
  intro x
  obtain ⟨a,b,hb,rep⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have bn := nonZeroDivisors.ne_zero hb
  let I := Ideal.span {b}
  let q := I.absNorm
  have nz : q ≠ 0 := by
    rw [show q = I.absNorm from rfl, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact mt Ideal.span_singleton_eq_bot.mp bn
  have qk : (q:K) ≠ 0 := by exact_mod_cast nz
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero nz
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have eq : x*(q:K) = (a*r : 𝓞 K) := by
    have qeq : (q:K) = (b:K)*r := by
      simpa only [map_natCast,map_mul,RingOfIntegers.coe_eq_algebraMap] using
        congrArg (algebraMap (𝓞 K) K) hr
    have nb : (b:K) ≠ 0 := by simpa using bn
    rw [←rep,qeq,←mul_assoc,div_mul_cancel₀ _ nb]
    exact (map_mul (algebraMap (𝓞 K) K) a r).symm
  obtain ⟨z,⟨y,hy⟩,hz⟩ := lifts q nz (a*r)
  have ze : (x-(y:K))*q = z := by
    have ey := congrArg (algebraMap (𝓞 K) K) hy
    simp only [map_sub,map_mul,map_natCast] at ey
    rw [sub_mul,eq]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
    linear_combination ey
  refine ⟨y,fun v ↦ ?_⟩
  have bound := hz v
  rw [←ze,map_mul,v.map_natCast] at bound
  exact le_of_mul_le_mul_right bound qp

theorem contractionScale (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ P.IsMaximal ∧ 2*C ≤ P.absNorm ∧
      ∀ a : ℕ, ∃ s : K, s ≠ 0 ∧
        (∀ x ∈ P^a, IsIntegral ℤ (s*(x:K))) ∧
        ∀ v : InfinitePlace K, (v s)^finrank ℚ K ≤ C/(P.absNorm:ℝ)^a := by
  obtain ⟨C,hC,inv⟩ := shortInverseIdealScalar K
  obtain ⟨X,hX,large⟩ := ((Filter.eventually_ge_atTop (2*C)).and
    (degreeOnePrimes_powerLower K numberFieldPrimeEstimates (by norm_num : (0:ℝ)<1) 1)).exists
  rw [Real.rpow_zero,one_mul] at large
  have pos : 0 < (degreeOnePrimes K X).card := by exact_mod_cast zero_lt_one.trans_le large
  obtain ⟨P,mem⟩ := Finset.card_pos.mp pos
  have hp : P ∈ primeDyad K X := (primeDyad_finite K X).mem_toFinset.mp (Finset.mem_filter.mp mem).1
  refine ⟨C,hC,P,hp.1,hp.2.1.isMaximal hp.1,hX.trans hp.2.2.1,?_⟩
  intro a
  have np : P^a ≠ ⊥ := pow_ne_zero _ hp.1
  obtain ⟨s,ns,hs,bound⟩ := inv _ np
  refine ⟨s,ns,?_,by simpa only [map_pow,Nat.cast_pow] using bound⟩
  intro x hx
  obtain ⟨y,hy⟩ := (inverseIdealScalar_square _ np s hs).1 x hx
  exact hy ▸ y.property

variable {K : Type} [Field K]

theorem shearCoefficients (P : Ideal (𝓞 K)) [P.IsMaximal] (a : ℕ) (s : K)
    (pull : ∀ x ∈ P^a, IsIntegral ℤ (s*(x:K))) (H : ℝ)
    (rounding : ∀ x : K, ∃ y : 𝓞 K, ∀ v : InfinitePlace K, v (x-y) ≤ H) :
    ∃ b : (𝓞 K ⧸ P^a) → K, (∀ i, ∀ v : InfinitePlace K, v (b i) ≤ H) ∧
      ∀ x z : 𝓞 K, z ∉ P → ∃ i, IsIntegral ℤ (s*x-b i*z) := by
  let J := P^a
  choose lift hl using (Ideal.Quotient.mk_surjective (I:=J))
  choose y hy using fun i ↦ rounding (s*(lift i:K))
  refine ⟨fun i ↦ s*(lift i:K)-y i, hy, ?_⟩
  intro x z nz
  let _ := Ideal.Quotient.field P
  have nonzero : Ideal.Quotient.mk P z ≠ 0 := by
    intro eq
    exact nz ((Ideal.Quotient.eq_zero_iff_mem).mp eq)
  obtain ⟨w,hw⟩ := projectiveResidue_inverseModPow (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective z nonzero a
  rw [Ideal.mk_ker] at hw
  let i := Ideal.Quotient.mk J (x*w)
  have congr : x*w-lift i ∈ J := Ideal.Quotient.eq.mp (hl i).symm
  have sub : x-lift i*z ∈ J := by
    rw [show x-lift i*z = x*(1-w*z)+z*(x*w-lift i) by ring]
    exact J.add_mem (J.mul_mem_left x hw) (J.mul_mem_left z congr)
  have int := pull _ sub
  refine ⟨i,?_⟩
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_sub] at int ⊢
  convert int.add ((y i).property.mul z.property) using 1
  ring!

end DimensionGrowth.SharpBox
