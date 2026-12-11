/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-! A single global scalar for all points of a residue class. An element of
the inverse ideal sends its first and second powers into the integers and
the ideal itself. A small such element has a simple pole at a large prime. -/

public noncomputable section
open NumberField Module MvPolynomial NumberField.mixedEmbedding MeasureTheory
open scoped nonZeroDivisors BigOperators NNReal ENNReal Matrix
namespace DimensionGrowth

/-- Minkowski in the inverse ideal, with an individual bound at every place. -/
theorem shortInverseIdealScalar (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ s : K, s ≠ 0 ∧ s ∈ (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ∧
        ∀ v : InfinitePlace K, (v s)^finrank ℚ K ≤ C/I.absNorm := by
  classical
  let C := (minkowskiBound K 1).toReal + 1
  have one : 1 ≤ C := le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine ⟨C,one,?_⟩
  intro I ne
  let J := Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr ne)
  have pos : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ne))
  let d := finrank ℚ K
  let R := (C/I.absNorm)^((d:ℝ)⁻¹)
  have pr : 0 ≤ R := Real.rpow_nonneg (div_nonneg (zero_le_one.trans one) pos.le) _
  have power : R^d = C/I.absNorm := Real.rpow_inv_natCast_pow
    (div_nonneg (zero_le_one.trans one) pos.le) finrank_pos.ne'
  let f (_ : InfinitePlace K) : ℝ≥0 := ⟨R,pr⟩
  have product : (∏ v : InfinitePlace K, (f v:ℝ)^v.mult) = C/I.absNorm := by
    change (∏ v : InfinitePlace K, R^v.mult) = _
    rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,power]
  have vol : minkowskiBound K J⁻¹ < volume (convexBodyLT K f) := by
    rw [convexBodyLT_volume]
    apply (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top ..).ne (by finiteness)).mp
    rw [inverse_content_bound I ne, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal, NNReal.coe_prod]
    simp_rw [NNReal.coe_pow,product]
    exact ((div_lt_div_iff_of_pos_right pos).mpr (by dsimp [C]; linarith)).trans_le
      (le_mul_of_one_le_left (div_nonneg (zero_le_one.trans one) pos.le)
        (by exact_mod_cast one_le_convexBodyLTFactor K))
  obtain ⟨s,hs,ns,small⟩ := exists_ne_zero_mem_ideal_lt K J⁻¹ vol
  exact ⟨s,ns,hs,fun v ↦ (pow_le_pow_left₀ (apply_nonneg ..) (small v).le d).trans_eq power⟩

/-- Multiplication by the same inverse-ideal element also lowers the order
of every second-order Taylor error by at most one. -/
theorem inverseIdealScalar_square {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K))
    (ne : I ≠ ⊥) (s : K) (hs : s ∈ (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹) :
    (∀ x ∈ I, ∃ y : 𝓞 K, (y:K) = s*(x:K)) ∧
    ∀ x ∈ I^2, ∃ y ∈ I, (y:K) = s*(x:K) := by
  let J := (I : FractionalIdeal (𝓞 K)⁰ K)
  have nj : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ne
  refine ⟨fun x hx ↦ (FractionalIdeal.mem_one_iff _).mp
    ((FractionalIdeal.mem_inv_iff nj).mp hs x (FractionalIdeal.mem_coeIdeal_of_mem _ hx)),?_⟩
  intro x hx
  have mem : (x:K) ∈ J^2 := by
    simpa only [J,← FractionalIdeal.coeIdeal_pow] using FractionalIdeal.mem_coeIdeal_of_mem
      (P := K) (𝓞 K)⁰ hx
  have h := FractionalIdeal.mul_mem_mul hs mem
  rw [pow_two,← mul_assoc,inv_mul_cancel₀ nj,one_mul] at h
  exact (FractionalIdeal.mem_coeIdeal _).mp h

/-- A small inverse-ideal scalar has an integral numerator and a unit
denominator presentation for its inverse at the specified prime. -/
theorem inverseIdealScalar_parameter {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (ne : I ≠ ⊥) (s : K) (ns : s ≠ 0)
    (hs : s ∈ (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹) (small : ∀ v : InfinitePlace K, v s ^ finrank ℚ K < 1) :
    ∃ π ∈ I, π ∉ I^2 ∧ ∃ b : 𝓞 K, b ∉ I ∧ (b:K)*s⁻¹ = π := by
  classical
  let J := (I : FractionalIdeal (𝓞 K)⁰ K)
  have nj : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ne
  obtain ⟨integral,second⟩ := inverseIdealScalar_square I ne s hs
  have moves : ¬ FractionalIdeal.spanSingleton (𝓞 K)⁰ s * J ≤ J := by
    intro h
    have le := mul_le_mul_left h J⁻¹
    rw [mul_assoc,mul_inv_cancel₀ nj,mul_one] at le
    obtain ⟨z,eq⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp
      (le (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ s))
    obtain ⟨v,hv⟩ := integer_has_large_place (x := z) (fun h ↦ ns (by simpa [h] using eq.symm))
    exact (small v).not_ge (eq ▸ one_le_pow₀ hv)
  rw [FractionalIdeal.spanSingleton_mul_le_iff] at moves
  push Not at moves
  obtain ⟨x,hx,out⟩ := moves
  obtain ⟨π,mem,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
  obtain ⟨b,hb⟩ := integral π mem
  have unit : b ∉ I := fun h ↦ out (hb ▸ FractionalIdeal.mem_coeIdeal_of_mem _ h)
  refine ⟨π,mem,fun h ↦ ?_,b,unit,by rw [hb]; field_simp⟩
  obtain ⟨c,hc,eq⟩ := second π h
  exact unit (RingOfIntegers.coe_injective (eq.trans hb.symm) ▸ hc)

/-- For arbitrary fixed K, at every sufficiently large nonzero prime
ideal one scalar works for every polynomial, integral centre, and point
of the same residue. It gives the actual tangent congruence and the
relative width O_K(B/N(I)) simultaneously. -/
theorem tangentResidue_scaledDifferences (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ I : Ideal (𝓞 K), I ≠ ⊥ → C < I.absNorm →
    ∃ (ρ : K) (π b : 𝓞 K), ρ ≠ 0 ∧ π ∈ I ∧ π ∉ I^2 ∧ b ∉ I ∧ (b:K)*ρ = π ∧
    ∀ (n : ℕ) (f : Poly (𝓞 K) n) (a x : Vec (𝓞 K) n) (B : ℝ), 0 ≤ B →
      eval a f = 0 → eval x f = 0 → (∀ i, x i-a i ∈ I) →
      (∀ i, integralWidth (a i:K) B) → (∀ i, integralWidth (x i:K) B) →
      ∃ y : Vec (𝓞 K) n, (∀ i, (x i:K) = (a i:K)+ρ*(y i:K)) ∧
        jetLinear f a y ∈ I ∧ ∀ i, integralWidth (y i:K) (C*B/I.absNorm) := by
  obtain ⟨D,hD,choose⟩ := shortInverseIdealScalar K
  let d := finrank ℚ K
  let C := D*2^d
  have enlarge : D ≤ C := le_mul_of_one_le_right (zero_le_one.trans hD) (one_le_pow₀ (by norm_num))
  refine ⟨C,hD.trans enlarge,?_⟩
  intro I ne large
  obtain ⟨s,ns,hs,arch⟩ := choose I ne
  have pos : 0 < (I.absNorm:ℝ) := (zero_lt_one.trans_le hD).trans (enlarge.trans_lt large)
  obtain ⟨π,mem,simple,b,unit,eq⟩ := inverseIdealScalar_parameter I ne s ns hs
    (fun v ↦ (arch v).trans_lt ((div_lt_one pos).mpr (enlarge.trans_lt large)))
  refine ⟨s⁻¹,π,b,inv_ne_zero ns,mem,simple,unit,eq,?_⟩
  intro n f a x B hB fa fx same wa wx
  obtain ⟨integral,second⟩ := inverseIdealScalar_square I ne s hs
  choose y hy using fun i ↦ integral _ (same i)
  have coord (i) : (y i:K) = s*((x i:K)-(a i:K)) := hy i
  refine ⟨y,fun i ↦ by rw [coord,inv_mul_cancel_left₀ ns]; ring,?_,?_⟩
  · have remainder := jetLinear_remainder f I I a x a same (by simp) same
    have tangent : jetLinear f a (x-a) ∈ I^2 := by simpa [fx,fa,pow_two] using (I*I).neg_mem remainder
    obtain ⟨z,hz,hz'⟩ := second _ tangent
    have equal : algebraMap (𝓞 K) K (jetLinear f a y) = (z:K) := by
      rw [hz']
      simp only [jetLinear,map_sum,map_mul,Pi.sub_apply,map_sub,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ * (y i:K) = _
      rw [coord]; ring
    exact RingOfIntegers.coe_injective equal ▸ hz
  · intro i
    let R := B^((d:ℝ)⁻¹)
    have diff := ((houseBound_of_relativeWidth hB (wx i)).sub (houseBound_of_relativeWidth hB (wa i))).relativeWidth
    have width (v : InfinitePlace K) : v ((x i:K)-(a i:K))^d ≤ 2^d*B := by
      have h : v ((x i:K)-(a i:K))^d ≤ (R+R)^d := diff.2 v
      rwa [← two_mul,mul_pow,show R^d = B from Real.rpow_inv_natCast_pow hB finrank_pos.ne'] at h
    refine ⟨(y i).property,fun v ↦ ?_⟩
    rw [coord,map_mul,mul_pow]
    exact (mul_le_mul (arch v) (width v) (by positivity) (by positivity)).trans_eq (by dsimp [C]; ring)

end DimensionGrowth
