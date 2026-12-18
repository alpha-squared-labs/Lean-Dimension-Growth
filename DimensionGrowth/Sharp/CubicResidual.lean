/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CubicGood
public import DimensionGrowth.Sharp.ProperSurface
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceCount
import Mathlib.Tactic

/-! At most O(B^3) points are charged for all the bad sections together.
The residual term on good sections is linear in the cube root of the cap. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpQuartic SharpCaps

theorem cubicSmallPlanes (K : Type) [Field K] [NumberField K] :
    ∃ A > (0:ℝ), ∀ F : Poly K 5, geoForm 3 F → ∀ B ≥ (2:ℝ),
      CardBound {q ∈ atHeight (hypersurface F) B | q ∉ offFlats 2 F B} (A*B^3) := by
  obtain ⟨a,ha,lin⟩ := linearSpacePoint_height_count K 5 2
  obtain ⟨H,hH,count⟩ := Result.sharpLinearDivisors K 2 3 (by decide)
  obtain ⟨C,hc,cost⟩ := Result.cubicCappedDivisors K 2
  have ap := zero_lt_one.trans_le ha
  refine ⟨C*(H+2*a),by positivity,?_⟩
  intro F geo B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let S := atHeight (hypersurface F) B
  have cl : cap F S 3 (cubeCap (2*a*B)) := by
    intro U dim _
    refine ((lin U dim B bo).subset ?_).weaken ?_
    · exact fun _ h ↦ ⟨h.2,h.1.2⟩
    · rw [cubeCap,Real.sq_sqrt (by positivity)]
      have d : B^(2+1)/planeHeight U ≤ B^3 := div_le_self (by positivity) (Height.one_le_mulHeight _)
      have y : B^2 ≤ B^3 := pow_le_pow_right₀ bo (by decide)
      exact (mul_le_mul_of_nonneg_left (add_le_add y d) ap.le).trans
        ((show a*(B^3+B^3) = 2*a*B^3 by ring).trans_le (by
          rw [mul_pow (2*a) B]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide)) (by positivity)))
  obtain ⟨fin,size⟩ := count F geo B bo
  let T := fin.toFinset
  have inside : ↑T ⊆ linearDivisors F := fun _ h ↦ (fin.mem_toFinset.mp h).1
  have num : (T.card:ℝ) ≤ H*B := by
    rw [←Set.ncard_eq_toFinset_card _ fin]
    exact size.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le bo (by norm_num)) hH.le)
  refine ((cost F geo B (2*a*B) bo (by positivity) S Set.Subset.rfl cl T inside).subset ?_).weaken ?_
  · rintro q ⟨mem,no⟩
    change ¬∀ W : Submodule K (Vec K 5), finrank K W = 3 → (∀ y ∈ W, eval y F = 0) →
        planeHeight W ≤ B → q ∉ linearPoints W at no
    push Not at no
    obtain ⟨W,rk,van,small,hit⟩ := no
    exact ⟨mem,W,fin.mem_toFinset.mpr ⟨⟨rk,van⟩,small⟩,hit⟩
  · rw [show ((↑(2:ℕ):ℝ)+1)*2/3 = 2 by norm_num,Real.rpow_two]
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right num (by positivity : 0 ≤ B^2)) le_rfl) hc.le).trans_eq
    ring

def Claim.cubicCappedThreefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ A > (0:ℝ), ∀ F : Poly K 5, geoForm 3 F → ∀ B L : ℝ, 2 ≤ B → 0 < L →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (cubeCap L) →
        CardBound S (A*(B^3+L*B^(5/2:ℝ)))

theorem Result.cubicCappedThreefold : Claim.cubicCappedThreefold := by
  intro K _ _
  obtain ⟨E,he,through⟩ := normalCover K 4 (by decide)
  obtain ⟨A,ha,planes⟩ := cubicSmallPlanes K
  obtain ⟨C,hc,good⟩ := cubicGoodSections K E he
  obtain ⟨D,hd,bad⟩ := Result.sharpBadHyperplanes K 4 3 (by decide) (by decide)
  obtain ⟨M,hm,piece⟩ := properSection K 4 2 (by decide) 3 (by decide) (by decide) (1/4) (by norm_num)
    (fun δ h _ ↦ fixedDegreeIntegralSurface_count K 4 δ h _ (by norm_num))
  have ep := zero_lt_one.trans_le he
  refine ⟨A+C+D*E^3*M,by positivity,?_⟩
  intro F geo B L hb hl S sub cl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/4:ℝ)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by norm_num))
  let T := {U : Submodule K (Vec K 5) |
    finrank K U = 4 ∧ planeHeight U ≤ R ∧ SharpPencil.bad F 3 U}
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats 2 F B) B
  simp only [Nat.cast_ofNat] at piece through
  have parts := cardBound_of_set_cover (bad F geo R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ M*B^(2+1/4:ℝ))
    (fun i ↦ piece F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hb)
  have power : D*R^3*(M*B^(2+1/4:ℝ)) = D*E^3*M*B^3 := by
    have e : (B^(1/4:ℝ))^3 * B^(2+1/4:ℝ) = B^3 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp,←Real.rpow_ofNat B 3]
      norm_num
    dsimp only [R]
    rw [mul_pow,←e]
    ring
  rw [power] at parts
  refine ((((planes F geo B hb).union (good F geo B L hb hl S sub cl)).union parts).subset ?_).weaken ?_
  · intro x hx
    obtain ⟨van,height⟩ := sub hx
    obtain ⟨U,rank,short,inside⟩ := through B bo x height
    by_cases large : x ∈ offFlats 2 F B
    · by_cases fail : SharpPencil.bad F 3 U
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,rank,short,fail⟩,⟨⟨van,inside⟩,large⟩,height⟩)
      · exact Or.inl (Or.inr ⟨hx,U,rank,short,fail,inside⟩)
    · exact Or.inl (Or.inl ⟨sub hx,large⟩)
  · linarith only [show 0 ≤ (A+D*E^3*M)*(L*B^(5/2:ℝ)) by positivity]

end DimensionGrowth
