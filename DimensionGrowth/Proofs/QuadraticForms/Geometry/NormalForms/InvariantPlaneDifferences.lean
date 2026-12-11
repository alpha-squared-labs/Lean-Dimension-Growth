/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Two original-box counts in the degenerate binary fibres of `Claim.twoShortDirections`. -/

public noncomputable section
open Module
open scoped BigOperators
namespace DimensionGrowth

/-- The actual differences of two points in one plane fibre cost
O(B²/J_D). Only the second minimum of D needs an upper bound in this
estimate. The centres of the fibres do not enter the constant. -/
theorem twoShortDirections_differenceCount (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Submodule K (Vec K n)) (B : ℝ),
      finrank K D = 2 → 1 ≤ B → relMinimum D 2 ≤ A*B →
      CardBound {u ∈ D | ∃ x ∈ integralBox K n B, ∃ y ∈ integralBox K n B, u = x-y}
        (C*B^2/planeHeight D) := by
  obtain ⟨L,hL,minima⟩ := lattice K n
  let R := (2:ℝ)^finrank ℚ K
  let M := max R A
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have oneM : 1 ≤ M := hA.trans (le_max_right ..)
  have lp := zero_lt_one.trans_le hL
  have mp := zero_lt_one.trans_le oneM
  refine ⟨L^2*M^2,by positivity,?_⟩
  intro D B dim hB bound
  let p := relMinimum D 1
  let q := relMinimum D 2
  have hp : 0 < p := zero_lt_one.trans_le (relMinimum_one_le D le_rfl (by omega))
  have hq : 0 < q := zero_lt_one.trans_le (relMinimum_one_le D (by decide) dim.ge)
  have first : p ≤ A*B := (relMinimum_mono D (by decide : 1 ≤ 2) dim.ge).trans bound
  have numerator := mul_le_mul_of_nonneg_right (show R ≤ M from le_max_left ..) (zero_le_one.trans hB)
  have factor (v : ℝ) (pos : 0 < v) (width : v ≤ A*B) :
      max 1 (R*B/v) ≤ M*B/v := max_le ((one_le_div pos).mpr
        (width.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hB))))
        (div_le_div_of_nonneg_right numerator pos.le)
  have jpos : 0 < planeHeight D := Height.mulHeight_pos _
  have jd := (minima D).1
  rw [dim] at jd
  simp [Fin.prod_univ_succ] at jd
  have card := (minima D).2.2 (0 : Vec K n) (R*B) (one_le_mul_of_one_le_of_one_le oneR hB)
  rw [dim] at card
  simp [Fin.prod_univ_succ] at card
  have sub : {u ∈ D | ∃ x ∈ integralBox K n B, ∃ y ∈ integralBox K n B, u = x-y} ⊆
      translateSet D 0 ∩ integralBox K n (R*B) := by
    rintro _ ⟨inside,x,hx,y,hy,rfl⟩
    exact ⟨(by simpa [translateSet] using inside),integralDifference_mem (zero_le_one.trans hB) hx hy⟩
  apply (card.subset sub).weaken
  change L*(max 1 (R*B/p)*max 1 (R*B/q)) ≤ _
  calc
    _ ≤ L*((M*B/p)*(M*B/q)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (factor p hp first) (factor q hq bound) (zero_le_one.trans (le_max_left ..))
        (by positivity)) lp.le
    _ = (L*M^2*B^2)/(p*q) := by ring
    _ ≤ (L^2*M^2)*B^2/planeHeight D := by
      apply (div_le_div_iff₀ (mul_pos hp hq) jpos).mpr
      calc
        _ ≤ (L*M^2*B^2)*(L*(p*q)) := mul_le_mul_of_nonneg_left jd (by positivity)
        _ = _ := by ring

/-- A translate of the full vector vertex contains at most one point of
each residue class modulo two in the original box. In particular this
bounds every translate of a one-dimensional radical lying in the vertex. -/
theorem shortFree_vertexTranslate_count {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {B : ℝ} (hB : 0 ≤ B) (free : shortFree F B) (a : Vec K n) :
    CardBound {x ∈ integralBox K n B | x-a ∈ vertex F} ((2:ℝ)^(n*finrank ℚ K)) := by
  classical
  obtain ⟨Q,inst,card,key,separate⟩ := shortFree_vertexResidues hB free
  let S := {x ∈ integralBox K n B | x-a ∈ vertex F}
  let code (x : S) := key ⟨x.val,x.property.1⟩
  have inject : Function.Injective code := by
    intro x y same
    let d := Fintype.linearCombination K (fun i ↦ MvPolynomial.pderiv i F)
    have vx : d (x.val-a) = 0 := x.property.2
    have vy : d (y.val-a) = 0 := y.property.2
    have diff := congrArg₂ (· - ·) vx vy
    rw [← map_sub,sub_sub_sub_cancel_right,sub_zero] at diff
    exact Subtype.ext (congrArg (fun v : integralBox K n B ↦ v.val) (separate _ _ same diff))
  let : Finite S := Finite.of_injective code inject
  have count := Nat.card_le_card_of_injective code inject
  rw [Nat.card_eq_fintype_card (α := Q),card] at count
  refine ⟨Set.toFinite S,?_⟩
  change ((Nat.card S : ℕ) : ℝ) ≤ _
  exact_mod_cast count

/-- A quadratic in the complementary coordinate of a vertex radical
leaves at most two parallel cosets. The cost per fibre is independent
of its translate and of the coefficients of its equation. -/
theorem vertexRadical_quadraticFibre_count {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {B : ℝ} (hB : 0 ≤ B) (free : shortFree F B)
    (S : Set (Vec K n)) (box : S ⊆ integralBox K n B) (level : Vec K n → K)
    (g : Polynomial K) (nz : g ≠ 0) (degree : g.natDegree ≤ 2)
    (on : ∀ x ∈ S, g.eval (level x) = 0)
    (radical : ∀ x ∈ S, ∀ y ∈ S, level x = level y → x-y ∈ vertex F) :
    CardBound S (2*(2:ℝ)^(n*finrank ℚ K)) := by
  classical
  let roots := g.roots.toFinset
  have num : roots.card ≤ 2 := (Multiset.toFinset_card_le _).trans (g.card_roots'.trans degree)
  have count : CardBound (roots : Set K) 2 := ⟨roots.finite_toSet, by
    rw [Set.ncard_coe_finset]
    exact_mod_cast num⟩
  let piece (t : (roots : Set K)) := {x ∈ S | level x = t.val}
  apply cardBound_of_set_cover count S piece
  · intro x hx
    have root : level x ∈ roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (on x hx))
    exact ⟨⟨level x,root⟩,hx,rfl⟩
  · positivity
  · intro t
    rcases Set.eq_empty_or_nonempty (piece t) with empty | ⟨a,ha⟩
    · rw [empty]
      exact ⟨Set.finite_empty,by simp⟩
    exact (shortFree_vertexTranslate_count hB free a).subset fun x hx ↦
      ⟨box hx.1,radical x hx.1 a ha.1 (hx.2.trans ha.2.symm)⟩

end DimensionGrowth
