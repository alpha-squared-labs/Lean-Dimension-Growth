/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationNorms

/-! Specialization of a base-point-free polynomial tuple over a number field.
The list of integer parameters and the height constant are uniform in the
coefficients. A prescribed bounded number of parameters may be discarded. -/

public noncomputable section
open NumberField Module
namespace DimensionGrowth

/-- Among any integer nodes a nonzero polynomial over a characteristic-zero
field excludes at most its degree, including when its coefficients are geometric. -/
theorem polynomialExceptionalNodes {k : Type*} [Field k] [CharZero k] (P : Polynomial k)
    (nonzero : P ≠ 0) (T : Finset ℤ) :
    ∃ bad : Finset ℤ, bad.card ≤ P.natDegree ∧ ∀ t ∈ T, t ∉ bad → P.eval (t:k) ≠ 0 := by
  classical
  let bad := T.filter (fun t : ℤ ↦ P.IsRoot (t:k))
  have bound : bad.card ≤ P.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℤ ↦ (t:k))
    · exact fun t ht ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr (Finset.mem_filter.mp ht).2)
    · exact Int.cast_injective.injOn
  exact ⟨bad,bound.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)),
    fun _ ht outside zero ↦ outside (Finset.mem_filter.mpr ⟨ht,zero⟩)⟩

private theorem polynomialArray_ne_zero {K : Type} [Field K] {m d : ℕ}
    (g : Fin m → Polynomial K) (deg : ∀ j, (g j).natDegree ≤ d)
    (nz : ∃ j, g j ≠ 0) : polynomialArray g d ≠ 0 := by
  obtain ⟨j,hj⟩ := nz
  intro zero
  apply hj
  ext l
  by_cases h : l ≤ d
  · simpa [polynomialArray] using congrFun zero (j,⟨l,by omega⟩)
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg j) (by omega : d < l))]

/-- The same node works at every finite and infinite place. The exceptional
set is allowed to depend on the tuple. -/
theorem polynomialTuple_specialization_on_nodes (K : Type) [Field K] [NumberField K]
    (m d exceptions : ℕ) [NeZero m] (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ M : ℕ, ∀ T : Finset ℤ, M ≤ T.card → ∃ C ≥ (1:ℝ), ∀ g : Fin m → Polynomial K,
      (∀ j, (g j).natDegree ≤ d) →
      (∀ z : Alg K, ∃ j, (g j).eval₂ (algebraMap K (Alg K)) z ≠ 0) →
      ∀ bad : Finset ℤ, bad.card ≤ exceptions →
        ∃ t ∈ T, t ∉ bad ∧ Height.mulHeight (polynomialArray g d) ^ (1-ξ) ≤
          C * Height.mulHeight (fun j ↦ (g j).eval (t:K)) := by
  classical
  let k := finrank ℚ K
  let A := (2*d+1)*k
  obtain ⟨n,hn⟩ := exists_nat_gt ((A*d:ℕ)/ξ)
  let M := n+1+d+exceptions+Fintype.card (InfinitePlace K)*d
  refine ⟨M,?_⟩
  intro T cardT
  obtain ⟨b,hb,balance⟩ := balancedPolynomialTuple K
  obtain ⟨R,hR,resultant⟩ := polynomialTuple_bezout_norm K m d
  obtain ⟨D,hD,product⟩ := specializations_norm_product K T d
  obtain ⟨V,hV,arch⟩ := integerNodes_archimedean K T d
  let E := R*b^A
  let C := V^k*(E^d*D^T.card)
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hb)
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) (one_le_pow₀ hD)),?_⟩
  intro g deg free bad badSize
  obtain ⟨j,hj⟩ := free 0
  have ng := polynomialArray_ne_zero g deg ⟨j,fun eq ↦ hj (by simp [eq])⟩
  let H := Height.mulHeight (polynomialArray g d)
  have hH : 1 ≤ H := Height.one_le_mulHeight _
  obtain ⟨a,G,lift,degG,house⟩ := balance m d g deg ng
  let f (j : Fin m) := Polynomial.C (a:K)*g j
  let ι := algebraMap K (Alg K)
  have base (j) : (G j).map (algebraMap (𝓞 K) (Alg K)) = (f j).map ι := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K (Alg K),← Polynomial.map_map,lift]
  have freeG (z : Alg K) : ∃ j, ((G j).map (algebraMap (𝓞 K) (Alg K))).eval z ≠ 0 := by
    obtain ⟨i,hi⟩ := free z
    refine ⟨i,?_⟩
    rw [base,Polynomial.eval_map,show f i = Polynomial.C (a:K) * g i from rfl,
      Polynomial.eval₂_mul,Polynomial.eval₂_C]
    exact mul_ne_zero ((map_ne_zero ι).mpr a.ne_zero) hi
  obtain ⟨r,u,nr,id,hr⟩ := resultant G (b*H) (one_le_mul_of_one_le_of_one_le hb hH) degG house freeG
  have rootBound : ((Ideal.span {r}).absNorm : ℝ) ≤ E*H^A := by simpa only [E,A,k,mul_pow,mul_assoc] using hr
  have atArray : polynomialArray f d = (a:K) • polynomialArray g d :=
    funext fun i ↦ Polynomial.coeff_C_mul _
  have hf : Height.mulHeight (polynomialArray f d) = H := by
    rw [atArray,Height.mulHeight_smul_eq_mulHeight _ a.ne_zero]
  have nG : polynomialArray G d ≠ 0 := by
    intro z
    apply ng
    funext i
    have h := congrArg (algebraMap (𝓞 K) K) (congrFun z i)
    change algebraMap (𝓞 K) K ((G i.1).coeff i.2) = algebraMap (𝓞 K) K 0 at h
    rwa [← Polynomial.coeff_map,lift,Polynomial.coeff_C_mul,map_zero,mul_eq_zero,
      or_iff_right a.ne_zero] at h
  let I := ((polynomialTupleContent G d).absNorm : ℝ)
  have hI : 1 ≤ I := by
    change (1:ℝ) ≤ ((polynomialTupleContent G d).absNorm:ℝ)
    suffices (polynomialTupleContent G d).absNorm ≠ 0 by
      exact_mod_cast (show 1 ≤ (polynomialTupleContent G d).absNorm from Nat.pos_of_ne_zero this)
    intro h
    apply nG
    funext i
    have mem : polynomialArray G d i ∈ polynomialTupleContent G d := Ideal.subset_span (Set.mem_range_self i)
    simpa only [Pi.zero_apply,Ideal.absNorm_eq_zero_iff.mp h,Ideal.mem_bot] using mem
  obtain ⟨s,sub,size,large⟩ := arch m f (fun i ↦ (Polynomial.natDegree_C_mul_le ..).trans (deg i))
  let S := s \ bad
  have subS : S ⊆ T := Finset.sdiff_subset.trans sub
  have remaining : s.card ≤ S.card + bad.card := by
    dsimp only [S]
    have := Finset.card_sdiff_add_card_inter s bad
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := bad))
    omega
  have enough : n+1+d ≤ S.card := by dsimp only [M] at cardT; omega
  have exp : ((A*d:ℕ):ℝ) ≤ ξ * S.card := by
    have h := (div_lt_iff₀ hξ).mp hn
    rw [mul_comm (n:ℝ) ξ] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show n ≤ S.card by omega)) hξ.le)
  let val (t : ℤ) := ((polynomialValueContent G t).absNorm : ℝ)
  obtain ⟨t,ht,small⟩ := smallNorm_of_product S d A hH hE hD hI (Nat.cast_nonneg _) rootBound
    (by omega) exp val (product m G u r nr degG id nG S subS (by omega))
  have ht' := Finset.mem_sdiff.mp ht
  have ny : (fun j ↦ (G j).eval (t : 𝓞 K)) ≠ 0 := by
    obtain ⟨i,hi⟩ := freeG (t:Alg K)
    intro zero
    apply hi
    rw [Polynomial.eval_map]
    let mapR := algebraMap (𝓞 K) (Alg K)
    have h := congrArg mapR (congrFun zero i)
    change mapR ((G i).eval (t : 𝓞 K)) = mapR 0 at h
    rw [← Polynomial.eval₂_at_apply,map_intCast,map_zero] at h
    exact h
  have cmp := specialization_height_comparison G t f lift nG ny (large t ht'.1)
  have valF : (fun j ↦ (f j).eval (t:K)) = (a:K) • (fun j ↦ (g j).eval (t:K)) := by
    funext i; simp [f]
  rw [hf,valF,Height.mulHeight_smul_eq_mulHeight _ a.ne_zero] at cmp
  let B := Height.mulHeight (fun j ↦ (g j).eval (t:K))
  have htSize : S.card ≤ T.card := Finset.card_le_card subS
  have control : val t ≤ (E^d * D^T.card)*I*H^ξ := by
    refine small.trans ?_
    gcongr
  have posH : 0 < H := zero_lt_one.trans_le hH
  refine ⟨t,subS ht,ht'.2,?_⟩
  change H^(1-ξ) ≤ C*B
  rw [Real.rpow_sub posH,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos posH _)]
  apply le_of_mul_le_mul_right (a := I) _ (zero_lt_one.trans_le hI)
  calc
    H*I ≤ V^k*(B*val t) := cmp
    _ ≤ V^k*(B*((E^d * D^T.card)*I*H^ξ)) := by gcongr
    _ = _ := by dsimp only [C]; ring

/-- A fixed interval of integer nodes gives the specialization preserving conic coefficient height. -/
theorem polynomialTuple_specialization (K : Type) [Field K] [NumberField K]
    (m d exceptions : ℕ) [NeZero m] (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ (T : Finset ℤ) (C : ℝ), 1 ≤ C ∧ ∀ g : Fin m → Polynomial K,
      (∀ j, (g j).natDegree ≤ d) →
      (∀ z : Alg K, ∃ j, (g j).eval₂ (algebraMap K (Alg K)) z ≠ 0) →
      ∀ bad : Finset ℤ, bad.card ≤ exceptions →
        ∃ t ∈ T, t ∉ bad ∧ Height.mulHeight (polynomialArray g d) ^ (1-ξ) ≤
          C * Height.mulHeight (fun j ↦ (g j).eval (t:K)) := by
  obtain ⟨M,chooseNode⟩ := polynomialTuple_specialization_on_nodes K m d exceptions ξ hξ
  let T : Finset ℤ := (Finset.range M).map Nat.castEmbedding
  exact ⟨T,chooseNode T (by simp [T])⟩

end DimensionGrowth
