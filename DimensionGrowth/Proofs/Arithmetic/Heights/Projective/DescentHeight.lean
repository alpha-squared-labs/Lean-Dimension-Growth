/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.DegreeGrid
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! Uniform projective height counts from a cover by geometric components,
without bounds on the equation coefficients or their fields of definition. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem homogeneous_zeroLocus_smul {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) (h : ∀ f ∈ I, ∀ t : ℕ, homogeneousComponent t f ∈ I)
    {x : Vec k n} (hx : x ∈ zeroLocus k I) (a : k) : a • x ∈ zeroLocus k I := by
  intro g hg
  have each (t : ℕ) : aeval (R := k) (a • x) (homogeneousComponent t g) = 0 := by
    change eval (a • x) _ = 0
    rw [(homogeneousComponent_isHomogeneous t g).eval_smul,
      show eval x (homogeneousComponent t g) = 0 from hx _ (h g hg t), mul_zero]
  conv_lhs => rw [← sum_homogeneousComponent g]
  simp only [map_sum,each,Finset.sum_const_zero]

/-- A list of geometric projective primes of combined degree at most M
and cone dimension at most d gives O_{K,n}(M B^d) for the original
relative heights. All constants are chosen before the field of definition
of the cover, its equations, the point set, and the height. -/
theorem geometricCover_uniformHeightBound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ (M : ℕ) (E : Type) [Field E] [Algebra K E] (S : Set (Point K n))
      (d : ℕ), d ≤ n → ∀ pieces : List (Ideal (Poly E n) × ℕ × ℕ),
      (pieces.map (fun t ↦ t.2.2)).sum ≤ M →
      (∀ t ∈ pieces, IsProjectiveIdeal t.1 ∧ DimDegree t.1 t.2.1 t.2.2 ∧ 0 < t.2.2 ∧ t.2.1+1 ≤ d) →
      (∀ P ∈ S, ∃ t ∈ pieces, extendVec (algebraMap K E) P.rep ∈ zeroLocus E t.1) →
      ∀ B ≥ (1:ℝ), CardBound (atHeight S B) (C*M*B^d) := by
  classical
  obtain ⟨b,_,balanced⟩ := balancedRepresentative K
  let A := max 1 b
  let D := (3:ℝ)^Module.finrank ℚ K * A
  have hA : 1 ≤ A := le_max_left ..
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA
  refine ⟨max 1 (n*D^n),le_max_left ..,?_⟩
  intro M E _ _ S d hd pieces total properties cover B hB
  let ι := algebraMap K E
  choose a ha hab using balanced n
  let z (P : Point K n) := a P • P.rep
  let v (P : Point K n) := extendVec ι (z P)
  have nz (P) : z P ≠ 0 := smul_ne_zero (ha P) P.rep_ne_zero
  have project (P) : Projectivization.mk K (z P) (nz P) = P :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a P,rfl⟩).trans P.mk_rep
  have extendInj : Function.Injective (extendVec (n := n) ι) :=
    fun x y h ↦ funext fun j ↦ ι.injective (congrFun h j)
  have inj : Function.Injective v := by
    intro P Q h
    have eq : z P = z Q := extendInj h
    rw [← project P, ← project Q]
    congr 1
  let fin := atHeight_finite S B
  let T := fin.toFinset.image v
  have liftT {x} (hx : x ∈ T) : ∃ P ∈ atHeight S B, v P = x := by
    simpa [T,Set.Finite.mem_toFinset] using hx
  have nonzero (x) (hx : x ∈ T) : x ≠ 0 := by
    obtain ⟨P,_,rfl⟩ := liftT hx
    have eq : extendVec ι (0 : Vec K n) = 0 := funext fun _ ↦ ι.map_zero
    exact fun h ↦ nz P (extendInj (h.trans eq.symm))
  obtain ⟨width,card⟩ := integralWidth_card K (A*B) (one_le_mul_of_one_le_of_one_le hA hB)
  let W := width.toFinset
  let L := max 1 W.card
  let G (_ : Fin n) := W.image ι
  have hL : 1 ≤ L := le_max_left ..
  have hG (i) : (G i).card ≤ L := Finset.card_image_le.trans (le_max_right ..)
  have hgrid (x) (hx : x ∈ T) (i) : x i ∈ G i := by
    obtain ⟨P,hP,rfl⟩ := liftT hx
    apply Finset.mem_image_of_mem
    apply width.mem_toFinset.mpr
    exact ⟨(hab P).1 i,fun w ↦ ((hab P).2 i w).trans (mul_le_mul (le_max_right ..) hP.2
      P.mulHeight_pos.le (zero_le_one.trans hA))⟩
  let part (p : Ideal (Poly E n) × ℕ × ℕ) := T.filter (· ∈ zeroLocus E p.1)
  have bound := cardinal_le_cover_sum T pieces part (fun p ↦ n*p.2.2*L^d) (by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := liftT hx
    obtain ⟨p,hp,rep⟩ := cover P hP.1
    have eq : v P = ι (a P) • extendVec ι P.rep := funext fun j ↦ map_mul ι _ _
    exact ⟨p,hp,Finset.mem_filter.mpr ⟨hx,eq ▸ homogeneous_zeroLocus_smul p.1
      (properties p hp).1.1 rep _⟩⟩) (by
    intro p hp
    obtain ⟨prime,deg,pos,dim⟩ := properties p hp
    have le := coneGrid_degree_bound p.1 prime deg pos (part p) G hL hG
      (fun x hx ↦ hgrid x (Finset.mem_filter.mp hx).1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ nonzero x (Finset.mem_filter.mp hx).1)
    exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL dim)))
  rw [List.sum_map_mul_right, List.sum_map_mul_left] at bound
  have hcount := bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n total))
  have eq : T.card = (atHeight S B).ncard :=
    (Finset.card_image_of_injective _ inj).trans (Set.ncard_eq_toFinset_card _ fin).symm
  have widthLe : (L:ℝ) ≤ D*B := by
    have h : (W.card:ℝ) ≤ D*B := by
      simpa only [W, D, mul_assoc, Set.ncard_eq_toFinset_card _ width] using card
    exact_mod_cast max_le (one_le_mul_of_one_le_of_one_le hD hB) h
  refine ⟨fin,?_⟩
  calc
    _ ≤ (n:ℝ)*M*(L:ℝ)^d := by rw [← eq]; exact_mod_cast hcount
    _ ≤ (n:ℝ)*M*(D*B)^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) widthLe d) (by positivity)
    _ = ((n:ℝ)*M*D^d)*B^d := by rw [mul_pow]; ac_rfl
    _ = ((n:ℝ)*D^d)*M*B^d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hd) (Nat.cast_nonneg n (α:=ℝ))).trans (le_max_right ..))
      (Nat.cast_nonneg M)) (by positivity)

/-- A list of geometric projective primes of combined degree at most M
and cone dimension at most d gives O_{K,n,M}(B^d) for the original
relative heights. All constants are chosen before the field of definition
of the cover, its equations, the point set, and the height. -/
theorem geometricCover_height_bound (K : Type) [Field K] [NumberField K] (n M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [Field E] [Algebra K E] (S : Set (Point K n))
      (d : ℕ), d ≤ n → ∀ pieces : List (Ideal (Poly E n) × ℕ × ℕ),
      (pieces.map (fun t ↦ t.2.2)).sum ≤ M →
      (∀ t ∈ pieces, IsProjectiveIdeal t.1 ∧ DimDegree t.1 t.2.1 t.2.2 ∧ 0 < t.2.2 ∧ t.2.1+1 ≤ d) →
      (∀ P ∈ S, ∃ t ∈ pieces, extendVec (algebraMap K E) P.rep ∈ zeroLocus E t.1) →
      ∀ B ≥ (1:ℝ), CardBound (atHeight S B) (C*B^d) := by
  obtain ⟨C,one,all⟩ := geometricCover_uniformHeightBound K n
  refine ⟨C*max 1 (M:ℝ),mul_pos (zero_lt_one.trans_le one) (zero_lt_one.trans_le (le_max_left ..)),?_⟩
  intro E _ _ S d dim pieces total good cover B bOne
  exact (all M E S d dim pieces total good cover B bOne).weaken
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right ..) (zero_le_one.trans one))
      (pow_nonneg (zero_le_one.trans bOne) _))

end DimensionGrowth
