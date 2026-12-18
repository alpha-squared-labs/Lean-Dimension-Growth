/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ThreeCaps
public import DimensionGrowth.Sharp.ProperSurface
import Mathlib.Tactic

/-! Partition by a short hyperplane. Keep the rational low divisors global. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCaps
open SharpQuartic

def lowThree (K : Type) [Field K] [NumberField K] (k : ℕ) (a b d e : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ F : Poly K (k+3), geoForm 4 F → ∀ B L P J : ℝ, 2 ≤ B → 0 < L → 0 < P → 0 < J →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L → cap F S 3 P → cap F S 4 J →
      CardBound {q ∈ S | q ∉ offFlats k F B} (c*budget a b d e B L P J)

def goodThree (K : Type) [Field K] [NumberField K] (r : ℕ) (a b d e : ℝ) : Prop :=
  ∀ E ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K (r+1), geoForm 4 F → ∀ B L P J : ℝ,
    2 ≤ B → 0 < L → 0 < P → 0 < J →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L → cap F S 3 P → cap F S 4 J →
    CardBound {x ∈ S | ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧
        planeHeight U ≤ E*B^(1/(r:ℝ)) ∧ ¬SharpPencil.bad F 4 U ∧ x ∈ linearPoints U}
          (C*budget a b d e B L P J)

theorem stepThree (K : Type) [Field K] [NumberField K] (k : ℕ) (a b d e : ℝ)
    (loss : 1/((k+2:ℕ):ℝ)*↑(3:ℕ)+((k:ℝ)+1/10) ≤ a)
    (est : ∀ δ, 2 ≤ δ → δ ≤ 4 → varietyEstimate K (k+2) δ (· = k) (1/10))
    (prev : goodThree K (k+2) a b d e) (low : lowThree K k a b d e) :
    three K (k+3) a b d e := by
  obtain ⟨E,he,through⟩ := normalCover K (k+2) (by omega)
  obtain ⟨A,ha,flat⟩ := low
  obtain ⟨C,hc,good⟩ := prev E he
  obtain ⟨D,hd,bad⟩ := Result.sharpBadHyperplanes K (k+2) 4 (by omega) (by decide)
  obtain ⟨M,hm,piece⟩ := properSection K (k+2) k (by omega) 4 (by decide) le_rfl (1/10) (by norm_num) est
  have ep := zero_lt_one.trans_le he
  refine ⟨A+C+D*E^3*M,by positivity,?_⟩
  intro F geo B L P J hb hl hP hJ S sub cl cp cj
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/((k+2:ℕ):ℝ))
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let T := {U : Submodule K (Vec K (k+3)) |
    finrank K U = k+2 ∧ planeHeight U ≤ R ∧ SharpPencil.bad F 4 U}
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats k F B) B
  have parts := cardBound_of_set_cover (bad F geo R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ M*B^((k:ℝ)+1/10))
    (fun i ↦ piece F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hb)
  have small : D*R^3*(M*B^((k:ℝ)+1/10)) ≤ D*E^3*M*budget a b d e B L P J := by
    have le : (B^(1/((k+2:ℕ):ℝ)))^3 * B^((k:ℝ)+1/10) ≤ B^a := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp]
      exact Real.rpow_le_rpow_of_exponent_le bo loss
    have incl : B^a ≤ budget a b d e B L P J := by
      dsimp [budget,model]
      exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
    exact le_trans (le_of_eq (by dsimp only [R]; ring)) (mul_le_mul_of_nonneg_left
      (le.trans incl) (by positivity : 0 ≤ D*E^3*M))
  have lowCount := flat F geo B L P J hb hl hP hJ S sub cl cp cj
  have goodCount := good F geo B L P J hb hl hP hJ S sub cl cp cj
  rw [add_mul (A+C),add_mul A C]
  refine ((lowCount.union goodCount).union (parts.weaken small)).subset ?_
  intro x hx
  obtain ⟨van,height⟩ := sub hx
  obtain ⟨U,rank,short,inside⟩ := through B bo x height
  by_cases large : x ∈ offFlats k F B
  · by_cases fail : SharpPencil.bad F 4 U
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,rank,short,fail⟩,⟨⟨van,inside⟩,large⟩,height⟩)
    · exact Or.inl (Or.inr ⟨hx,U,rank,short,fail,inside⟩)
  · exact Or.inl (Or.inl ⟨hx,large⟩)

theorem divisorCost (K : Type) [Field K] [NumberField K] (k : ℕ) (a : ℝ)
    (slack : (k:ℝ)+1/2 ≤ a) :
    ∃ C > (0:ℝ), ∀ F : Poly K (k+3), geoForm 4 F → ∀ B W : ℝ, 2 ≤ B → 0 < W →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S (k+1) W →
      CardBound {q ∈ S | q ∉ offFlats k F B} (C*(B^a+W*B^(((k:ℝ)+1)/2))) := by
  obtain ⟨c,hc,divs⟩ := Result.quarticCappedDivisors K k
  obtain ⟨H,hH,count⟩ := Result.sharpLinearDivisors K k 4 (by decide)
  refine ⟨c*(H+1),by positivity,?_⟩
  intro F geo B W hb hw S sub cp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨fin,size⟩ := count F geo B bo
  let T := fin.toFinset
  have inside : ↑T ⊆ linearDivisors F := fun _ h ↦ (fin.mem_toFinset.mp h).1
  have num : (T.card:ℝ) ≤ H*B^(1/2:ℝ) := by
    rw [←Set.ncard_eq_toFinset_card _ fin]
    convert size using 3
    norm_num
  refine ((divs F geo B W bo hw S sub cp T inside).subset ?_).weaken ?_
  · rintro x ⟨mem,no⟩
    change ¬∀ V : Submodule K (Vec K (k+3)), finrank K V = k+1 → (∀ y ∈ V, eval y F = 0) →
        planeHeight V ≤ B → x ∉ linearPoints V at no
    push Not at no
    obtain ⟨V,rk,van,small,hit⟩ := no
    exact ⟨mem,V,fin.mem_toFinset.mpr ⟨⟨rk,van⟩,small⟩,hit⟩
  · have main : (T.card:ℝ)*B^k ≤ H*B^a := by
      refine (mul_le_mul_of_nonneg_right num (by positivity : 0 ≤ B^k)).trans ?_
      rw [mul_assoc,←Real.rpow_natCast B k,←Real.rpow_add bp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) hH.le
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [main,show 0 ≤ H*(W*B^(((k:ℝ)+1)/2)) by positivity,show 0 ≤ B^a by positivity]

end DimensionGrowth.SharpCaps
