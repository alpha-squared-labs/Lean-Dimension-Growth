/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicPrimeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicReduction
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxRepresentatives
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-! The direction count needed for the small-weight cone in the ruled affine cubic estimate.
Only the product of the three relative coordinate widths is used. -/

public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

/-- The same normalization retains unequal widths and makes a vector
nonzero at every prime above a fixed norm bound depending only on K. -/
theorem projectiveBox_goodRepresentatives (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (p : Point K n) (W : Vec ℝ n) (x : Vec (𝓞 K) n),
      (∃ t : K, t ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ x = t • p.rep) →
      (∀ i, integralWidth (x i : K) (W i)) →
      ∃ z : Vec (𝓞 K) n, (∃ t : K, t ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ z = t • p.rep) ∧
        (∀ i, integralWidth (z i : K) (D*W i)) ∧ ∀ (k : Type) [Field k] (red : 𝓞 K →+* k),
          D < ((RingHom.ker red).absNorm : ℝ) → red ∘ z ≠ 0 := by
  obtain ⟨D,hD,normalize⟩ := integralRepresentative_boundedContent K
  refine ⟨D,hD,?_⟩
  intro n p W x ⟨t,nt,repr⟩ bounds
  have nx : x ≠ 0 := by
    intro h
    apply smul_ne_zero nt p.rep_ne_zero
    rw [← repr,h]
    rfl
  obtain ⟨a,z,na,coord,size,content⟩ := normalize x nx
  have lift : (algebraMap (𝓞 K) K) ∘ z = (a*t) • p.rep := by
    rw [mul_smul,← repr]
    exact funext coord
  refine ⟨z,⟨a*t,mul_ne_zero na nt,lift⟩,?_,?_⟩
  · intro i
    refine ⟨(z i).property,fun v ↦ ?_⟩
    rw [coord,map_mul,mul_pow]
    exact mul_le_mul (size v) ((bounds i).2 v) (pow_nonneg (apply_nonneg ..) _)
      (zero_le_one.trans hD)
  · intro k _ red big vanish
    let J := Ideal.span (Set.range z)
    have sub : J ≤ RingHom.ker red := Ideal.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact congrFun vanish i)
    have nJ : J ≠ ⊥ := by
      intro eq
      apply smul_ne_zero (mul_ne_zero na nt) p.rep_ne_zero
      rw [← lift]
      funext i
      have mem : z i ∈ J := Ideal.subset_span (Set.mem_range_self i)
      have zero : z i = 0 := by simpa [eq] using mem
      exact (congrArg (algebraMap (𝓞 K) K) zero).trans (map_zero _)
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nJ))
      (Ideal.absNorm_dvd_absNorm_of_le sub)
    exact big.not_ge ((Nat.cast_le.mpr le).trans content)

/-- For fixed K, coefficient exponent A and width-product constant C₀,
the number of represented directions is O(B) whenever ∏ Wᵢ ≤ C₀ B⁴.
The good reduction input selects the prime. No primitivity, reduction,
or individual polynomial bounds on the widths are required of the caller. -/
theorem smoothCubic_directionBox (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    (A C₀ : ℝ) (hA : 1 ≤ A) (hC : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 2 ≤ B → ∀ (F : Poly (𝓞 K) 3) (W : Vec ℝ 3),
      F.IsHomogeneous 3 → Irreducible (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      singularCone (geometric (MvPolynomial.map (algebraMap (𝓞 K) K) F)) ⊆ {0} →
      (∀ d, integralWidth (F.coeff d : K) (B^A)) →
      (∀ i, 0 < W i) → (∏ i, W i) ≤ C₀*B^4 → ∀ S : Finset (Point K 3),
      (∀ p : S, p.val ∈ hypersurface (MvPolynomial.map (algebraMap (𝓞 K) K) F)) →
      (∀ p : S, ∃ x : Vec (𝓞 K) 3, (∃ t : K, t ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ x = t • p.val.rep) ∧
        ∀ i, integralWidth (x i : K) (W i)) → (S.card : ℝ) ≤ C*B := by
  classical
  obtain ⟨D,hD,normalize⟩ := projectiveBox_goodRepresentatives K
  obtain ⟨B₀,choosePrime⟩ := smoothPlaneCubic_goodReduction good K A 1 hA zero_lt_one
  let T₀ := max 0 B₀
  let U := (Nat.factorial 9 : ℝ)^(finrank ℚ K) * (D^3*C₀)^9
  let L := D+U+1
  have posD : 0 < D := zero_lt_one.trans_le hD
  have posU : 0 < U := by dsimp [U]; positivity
  have bigL : 1 ≤ L := by dsimp [L]; linarith
  have posL := zero_lt_one.trans_le bigL
  have nT₀ : 0 ≤ T₀ := le_max_left ..
  refine ⟨108*L*(1+T₀),by positivity,?_⟩
  intro B hB F W hom irr smooth coeff pos width S on represents
  let T := B+T₀
  have oneB : 1 ≤ B := by linarith
  have hT : B ≤ T := le_add_of_nonneg_right nT₀
  have one : 1 ≤ T := oneB.trans hT
  have hB₀ : B₀ ≤ T := (le_max_right 0 B₀).trans (le_add_of_nonneg_left (by linarith))
  have scale : T^(1:ℝ) ≤ L*T := by rw [Real.rpow_one]; exact le_mul_of_one_le_left (by linarith) bigL
  have coeffT (d) : integralWidth (F.coeff d : K) (T^A) := ⟨(coeff d).1,fun v ↦
    ((coeff d).2 v).trans (Real.rpow_le_rpow (by linarith) hT (by linarith))⟩
  obtain ⟨q,hq,_,reduce⟩ := choosePrime T hB₀ (L*T) scale F hom coeffT smooth
  let k := 𝓞 K ⧸ q.asIdeal
  let : q.asIdeal.IsMaximal := hq.2.1.isMaximal hq.1
  let : Field k := Ideal.Quotient.field q.asIdeal
  let : Finite k := Ideal.finiteQuotientOfFreeOfNeBot q.asIdeal hq.1
  let : Fintype k := Fintype.ofFinite k
  let red := Ideal.Quotient.mk q.asIdeal
  have ker : RingHom.ker red = q.asIdeal := Ideal.mk_ker
  let ρ := (algebraMap k (Alg k)).comp red
  have kerρ : RingHom.ker ρ = q.asIdeal := by
    ext a
    change algebraMap k (Alg k) (red a) = 0 ↔ a ∈ q.asIdeal
    rw [map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  have redSmooth : singularCone (MvPolynomial.map red F) ⊆ {0} := by
    apply singularCone_baseField
    simpa only [geometric,map_map,ρ] using reduce (Alg k) ρ kerρ
  have larger : D < ((RingHom.ker red).absNorm : ℝ) := by
    rw [ker]
    exact (show D < L by dsimp [L]; linarith).trans_le
      ((le_mul_of_one_le_right posL.le one).trans hq.2.2.1)
  let V := fun i ↦ D*W i
  have vol : (∏ i, V i) ≤ (D^3*C₀)*T^4 := by
    simp only [V,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ D^3*(C₀*B^4) := mul_le_mul_of_nonneg_left width (by positivity)
      _ ≤ (D^3*C₀)*T^4 := by rw [mul_assoc]; gcongr
  have budget : (Nat.factorial 9 : ℝ)^(finrank ℚ K) * (∏ i, V i)^9 <
      ((RingHom.ker red).absNorm : ℝ)^36 := by
    rw [ker]
    calc
      _ ≤ (Nat.factorial 9 : ℝ)^(finrank ℚ K) * ((D^3*C₀)*T^4)^9 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (Finset.prod_nonneg fun i _ ↦ (mul_pos posD (pos i)).le) vol _) (by positivity)
      _ = U*T^36 := by dsimp [U]; ring
      _ < L^36*T^36 := by
        apply mul_lt_mul_of_pos_right _ (pow_pos (zero_lt_one.trans_le one) _)
        exact (show U < L by dsimp [L]; linarith).trans_le (le_self_pow₀ bigL (by decide))
      _ = (L*T)^36 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg posL.le (zero_le_one.trans one)) hq.2.2.1 _
  choose x lifts bounds using represents
  choose z repr sizes primitive using fun p : S ↦ normalize p.val W (x p) (lifts p) (bounds p)
  have zero (p : S) : eval (z p) F = 0 := by
    obtain ⟨t,_,eq⟩ := repr p
    apply RingOfIntegers.coe_injective (K := K)
    change (algebraMap (𝓞 K) K) (eval (z p) F) = 0
    rw [map_eval,eq,(hom.map _).eval_smul,show eval p.val.rep _ = 0 from on p,mul_zero]
  have cnt := smoothCubic_goodPrime_card red Ideal.Quotient.mk_surjective (ker.trans_ne hq.1)
    F hom irr (singularCone_baseField smooth) redSmooth V (fun i ↦ mul_pos posD (pos i)) budget
    S z repr sizes zero (fun p ↦ primitive p k red larger)
  have cardk : Fintype.card k = q.asIdeal.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  rw [cardk] at cnt
  have Tbound : T ≤ (1+T₀)*B := by
    rw [add_mul,one_mul]
    exact add_le_add (le_refl B) (le_mul_of_one_le_right nT₀ oneB)
  calc
    (S.card : ℝ) ≤ 54*(q.asIdeal.absNorm : ℝ) := by exact_mod_cast cnt
    _ ≤ 54*(2*(L*T)) := by gcongr; exact hq.2.2.2
    _ ≤ 54*(2*(L*((1+T₀)*B))) := by gcongr
    _ = _ := by ring

end DimensionGrowth
