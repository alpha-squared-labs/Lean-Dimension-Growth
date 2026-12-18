/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalExceptional
import Mathlib.Tactic

/-! The three kinds of sections and the low linear divisors. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpNormal
open SharpQuartic SharpCaps

def lowCost (K : Type) [Field K] [NumberField K] (k : ℕ) (a s : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K (k+3), geoForm 3 F → ∀ B P : ℝ, 2 ≤ B → 0 < P →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 3 (cubeCap P) →
    CardBound {x ∈ S | x ∉ offFlats k F B} (C*(B^a + P*B^s))

theorem lowCostOfCap (K : Type) [Field K] [NumberField K] (k : ℕ) (a : ℝ)
    (ha : 2/3+(k:ℝ) ≤ a) :
    ∃ C > (0:ℝ), ∀ F : Poly K (k+3), geoForm 3 F → ∀ B W : ℝ, 2 ≤ B → 0 < W →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S (k+1) (cubeCap W) →
    CardBound {x ∈ S | x ∉ offFlats k F B} (C*(B^a + W*B^(((k:ℝ)+1)*2/3))) := by
  obtain ⟨H,hH,count⟩ := Result.sharpLinearDivisors K k 3 (by decide)
  obtain ⟨C,hc,cost⟩ := Result.cubicCappedDivisors K k
  refine ⟨C*(H+1),by positivity,?_⟩
  intro F geo B W hb hw S sub cl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨fin,size⟩ := count F geo B bo
  let T := fin.toFinset
  have inside : ↑T ⊆ linearDivisors F := fun _ h ↦ (fin.mem_toFinset.mp h).1
  have num : (T.card:ℝ)*B^k ≤ H*B^a := by
    rw [←Set.ncard_eq_toFinset_card _ fin]
    refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
    rw [mul_assoc,Nat.cast_ofNat,←Real.rpow_natCast B k,←Real.rpow_add bp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo ha) hH.le
  refine ((cost F geo B W bo hw S sub cl T inside).subset ?_).weaken ?_
  · rintro q ⟨mem,no⟩
    change ¬∀ V : Submodule K (Vec K (k+3)), finrank K V = k+1 → (∀ y ∈ V, eval y F = 0) →
        planeHeight V ≤ B → q ∉ linearPoints V at no
    push Not at no
    obtain ⟨V,rk,van,small,hit⟩ := no
    exact ⟨mem,V,fin.mem_toFinset.mpr ⟨⟨rk,van⟩,small⟩,hit⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [num,show 0 ≤ B^a by positivity,show 0 ≤ H*(W*B^(((k:ℝ)+1)*2/3)) by positivity]

theorem step (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 2 ≤ k)
    (p q s t a b d e u v ε : ℝ)
    (ma : momentAt K (k+2) p 0) (mb : momentAt K (k+2) q 0)
    (md : momentAt K (k+2) s 0) (me : momentAt K (k+2) t 0)
    (pa : nextExponent 0 (k+2) p ≤ a) (qb : nextExponent 0 (k+2) q ≤ b)
    (sd : nextExponent 0 (k+2) s ≤ d) (te : nextExponent 0 (k+2) t ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ua : u+1 ≤ a) (vb : v+1 ≤ b)
    (heps : 0 < ε) (low : 1/((k+2:ℕ):ℝ)*3+(k+ε) ≤ a)
    (prev : regEstimate K (k+2) p q s t) (ord : ordinary K (k+2) u v)
    (est : ∀ δ, 2 ≤ δ → δ ≤ 4 → varietyEstimate K (k+2) δ (· = k) ε)
    (flat : lowCost K k a d) : regEstimate K (k+3) a b d e := by
  obtain ⟨E,he,through⟩ := normalCover K (k+2) (by omega)
  obtain ⟨A,hA,good⟩ := sumRegular K (k+2) (by omega) p q s t a b d e E he ma mb md me pa qb sd te prev
  obtain ⟨C,hc,other⟩ := uncertified K (k+2) (by omega) u v a b E hu hv ua vb he ord
  obtain ⟨D,hd,bad⟩ := Result.sharpBadHyperplanes K (k+2) 3 (by omega) (by decide)
  obtain ⟨M,hm,piece⟩ := properSection K (k+2) k (by omega) 3 (by decide) (by decide) ε heps est
  obtain ⟨V,hV,planes⟩ := flat
  have ep := zero_lt_one.trans_le he
  refine ⟨V+A+C+D*E^3*M,by positivity,?_⟩
  intro F geo reg B L P J hb hl hp hj scale S sub cl cp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/((k+2:ℕ):ℝ))
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let T := {U : Submodule K (Vec K (k+3)) |
    finrank K U = k+2 ∧ planeHeight U ≤ R ∧ SharpPencil.bad F 3 U}
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats k F B) B
  have parts := cardBound_of_set_cover (bad F geo R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ M*B^((k:ℝ)+ε))
    (fun i ↦ piece F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hb)
  have bound : D*R^3*(M*B^((k:ℝ)+ε)) ≤ D*E^3*M*B^a := by
    dsimp only [R]
    rw [mul_pow,←Real.rpow_mul_natCast bp.le,Nat.cast_ofNat]
    refine le_trans (b:=D*E^3*M*B^(1/((k+2:ℕ):ℝ)*3+(k+ε))) ?_
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo low) (by positivity))
    simp only [Real.rpow_add bp]; exact le_of_eq (by ring)
  have one := planes F geo B P hb hp S sub cp
  have two := good F geo B L P J hb hl hp hj scale S sub cl cp
  have three := other F geo reg B L hb hl S sub cl
  refine ((((one.union two).union three).union (parts.weaken bound)).subset ?_).weaken ?_
  · intro x hx
    obtain ⟨van,height⟩ := sub hx
    obtain ⟨U,rank,short,inside⟩ := through B bo x height
    by_cases large : x ∈ offFlats k F B
    · by_cases fail : SharpPencil.bad F 3 U
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,rank,short,fail⟩,⟨⟨van,inside⟩,large⟩,height⟩)
      · by_cases ok : stable (geometric F) (baseSpace U)
        · exact Or.inl (Or.inl (Or.inr ⟨hx,U,rank,short,ok,inside⟩))
        · exact Or.inl (Or.inr ⟨hx,U,rank,short,ok,fail,inside⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hx,large⟩))
  · dsimp only [budget,model]
    linarith only [show 0 ≤ (V+D*E^3*M)*(L*B^b) by positivity,
      show 0 ≤ (C+D*E^3*M)*(P*B^d) by positivity,
      show 0 ≤ (V+C+D*E^3*M)*(J*B^e) by positivity]

end DimensionGrowth.SharpNormal
