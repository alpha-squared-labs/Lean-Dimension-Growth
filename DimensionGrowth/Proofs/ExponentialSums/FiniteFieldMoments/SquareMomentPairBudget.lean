/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentBase
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentCubic

/-! Summing the signed W-pairs on the zero inverse-difference locus
for a single square output. Both possible leading coefficients of the
original ternary cubic are retained. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- The only pairs of a base triple and W on which the W-product can
have norm q². The fourth base point is the actual additive completion. -/
def squareMomentExceptional (d : Poly k 3) : Set (SquareBaseTriple k × k) :=
  {p | let (a,b,c) := p.1
       p.1 ∈ squareBaseMatches k ∧ squarePairCurvature d (a+b) p.2 = 0 ∧
       squarePairSlope d a b p.2 = 0 ∧ squarePairSlope d c (a+b-c) p.2 = 0}

/-- At most 11 q⁴ exceptional (base,W) pairs. When the W³ coefficient
is nonzero each base has at most one W. Otherwise ZW² is nonzero and
the two slope equations on opposite pairs determine their Z entries. -/
theorem squareMomentExceptional_count (d : Poly k 3) (two : (2:k) ≠ 0) (three : (3:k) ≠ 0)
    (lead : squareW3 d ≠ 0 ∨ squareLinearZ d ≠ 0) :
    (squareMomentExceptional d).ncard ≤ 11*Fintype.card k^4 := by
  classical
  let q := Fintype.card k
  let X := squareMomentExceptional d
  change X.ncard ≤ 11*q^4
  have total : (squareBaseMatches k).ncard ≤ 6*q^4 := squareMomentBase_count two
  by_cases cube : squareW3 d ≠ 0
  · have maps : Set.MapsTo Prod.fst X (squareBaseMatches k) := by rintro ⟨⟨a,b,c⟩,W⟩ h; exact h.1
    have inj : X.InjOn Prod.fst := by
      rintro ⟨⟨a,b,c⟩,W⟩ h ⟨t,V⟩ hv same
      change (a,b,c) = t at same
      subst t
      exact Prod.ext rfl (squarePairCurvature_injectiveW d (a+b) three cube (h.2.1.trans hv.2.1.symm))
    exact (Set.ncard_le_ncard_of_injOn Prod.fst maps inj).trans (total.trans (by omega))
  push Not at cube
  have zcoef := lead.resolve_left (not_not_intro cube)
  let r := -(squareLinearY d)/squareLinearZ d
  have slope (x : Vec k 2) (zero : squareWLinear d x = 0) : x 1 = r*x 0 := by
    apply mul_left_cancel₀ zcoef
    calc squareLinearZ d*x 1 = -(squareLinearY d)*x 0 := by
           change squareLinearY d*x 0+squareLinearZ d*x 1 = 0 at zero
           linear_combination zero
         _ = squareLinearZ d*(r*x 0) := by dsimp [r]; field_simp
  let M := {t ∈ squareBaseMatches k | t.1 0+t.2.1 0 ≠ 0 ∧ t.1 1+t.2.1 1=r*(t.1 0+t.2.1 0)}
  let Z := {t : SquareBaseTriple k | t.2.1 = -t.1 ∧ t.1 1=r*t.1 0 ∧ t.2.2 1=r*t.2.2 0}
  let all : Set k := Set.univ
  let F := M ×ˢ all
  let G := squareBaseMatches k ×ˢ ({0}:Set k)
  let H := Z ×ˢ all
  have cover : X ⊆ F ∪ G ∪ H := by
    rintro ⟨⟨a,b,c⟩,W⟩ ⟨base,curvature,left,right⟩
    have van : squareWLinear d (a+b) = 0 := by simpa [squarePairCurvature,cube] using curvature
    have s : a 1+b 1=r*(a 0+b 0) := slope _ van
    by_cases yz : a 0+b 0 = 0
    · by_cases ww : W=0
      · exact Or.inl (Or.inr ⟨base,ww⟩)
      have pairZero : a+b=0 := by
        funext i
        fin_cases i
        · exact yz
        · change a 1+b 1=0
          rw [s,yz,mul_zero]
      have opp := eq_neg_of_add_eq_zero_right pairZero
      have last : a+b-c = -c := by rw [pairZero,zero_sub]
      have both := (squarePairSlopes_opposite_iff d cube a c W ww two).mp
        ⟨opp ▸ left,last ▸ right⟩
      exact Or.inr ⟨⟨opp,slope a both.1,slope c both.2⟩,Set.mem_univ _⟩
    · exact Or.inl (Or.inl ⟨⟨base,yz,s⟩,Set.mem_univ _⟩)
  have allCard : all.ncard = q := by simp [all,q,Nat.card_eq_fintype_card]
  have cf : F.ncard ≤ 4*q^4 := calc
    _ = M.ncard*q := by rw [show F = _ from rfl,Set.ncard_prod,allCard]
    _ ≤ (4*q^3)*q := Nat.mul_le_mul_right _ (squareMomentBase_fixedSlope two r)
    _ = _ := by ring
  have cg : G.ncard ≤ 6*q^4 := by simpa [G,Set.ncard_prod] using total
  have ch : H.ncard ≤ q^4 := calc
    _ = Z.ncard*q := by rw [show H = _ from rfl,Set.ncard_prod,allCard]
    _ ≤ q^2*q := Nat.mul_le_mul_right _ (squareMomentBase_twoSlopes r)
    _ = q^3 := by ring
    _ ≤ q^4 := Nat.pow_le_pow_right (Fintype.card_pos (α := k)) (by decide)
  exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le (F ∪ G) H).trans
    (by have union := Set.ncard_union_le F G; omega))

/-- The whole zero inverse-difference signed W-contribution is at most
17 q⁶, independently of the residue field, its extensions, and all
coefficients. There are no restrictions on either of the two W-sums. -/
theorem squareMomentPairBudget (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (char : 3 < ringChar k)
    (d : Poly k 3) (hom : d.IsHomogeneous 3) (σ : k) (hs : σ ≠ 0)
    (lead : squareW3 d ≠ 0 ∨ squareLinearZ d ≠ 0) :
    ∑ t ∈ (squareBaseMatches k).toFinite.toFinset, ∑ W : k,
      ‖squareSignedPairSum ψ d σ W t.1 t.2.1 t.2.2 (t.1+t.2.1-t.2.2)‖ ≤ 17*residueSize k^6 := by
  classical
  have odd : ringChar k ≠ 2 := by omega
  have two := Ring.two_ne_zero odd
  have three : (3:k) ≠ 0 := fun zero ↦ (Nat.not_le.mpr char) (Nat.le_of_dvd (by decide : 0 < 3)
    ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by simpa using zero)))
  let q := residueSize k
  have qp : 0 ≤ q := by unfold q residueSize; positivity
  let F := (squareBaseMatches k).toFinite.toFinset
  let G := F ×ˢ (Finset.univ : Finset k)
  let X := squareMomentExceptional d
  let cost (p : SquareBaseTriple k × k) := ‖squareSignedPairSum ψ d σ p.2 p.1.1 p.1.2.1 p.1.2.2
    (p.1.1+p.1.2.1-p.1.2.2)‖
  have point (p : SquareBaseTriple k × k) (hp : p ∈ G) : cost p ≤ q+(if p ∈ X then q^2 else 0) := by
    obtain ⟨⟨a,b,c⟩,W⟩ := p
    have base := (squareBaseMatches k).toFinite.mem_toFinset.mp (Finset.mem_product.mp hp).1
    have pairSum : a+b = c+(a+b-c) := by abel
    change ‖squareSignedPairSum ψ d σ W a b c (a+b-c)‖ ≤ _
    rw [squareSignedPairSum_norm ψ hψ odd d hom σ W hs _ _ _ _ pairSum]
    by_cases hA : squarePairCurvature d (a+b) W = 0
    · by_cases slopes : squarePairSlope d a b W = 0 ∧ squarePairSlope d c (a+b-c) W = 0
      · have inX : ((a,b,c),W) ∈ X := ⟨base,hA,slopes⟩
        simpa [hA,slopes,inX,q] using qp
      · have out : ((a,b,c),W) ∉ X := fun inside ↦ slopes inside.2.2
        simpa [hA,slopes,out] using qp
    · have out : ((a,b,c),W) ∉ X := fun inside ↦ hA inside.2.1
      simp [hA,out,q]
  have cF : (F.card:ℝ) ≤ 6*q^4 := by
    rw [show F.card = (squareBaseMatches k).ncard from (Set.ncard_eq_toFinset_card _).symm]
    dsimp only [q,residueSize]
    exact_mod_cast squareMomentBase_count two
  have cG : (G.card:ℝ) ≤ 6*q^5 := calc
    _ = (F.card:ℝ)*q := by simp [G,q,residueSize]
    _ ≤ (6*q^4)*q := mul_le_mul_of_nonneg_right cF qp
    _ = _ := by ring
  have cX : ((G.filter (· ∈ X)).card:ℝ) ≤ 11*q^4 := by
    have sub : ((G.filter (· ∈ X) : Finset _) : Set _) ⊆ X := fun p hp ↦ (Finset.mem_filter.mp hp).2
    have nc := (Set.ncard_le_ncard sub).trans (squareMomentExceptional_count d two three lead)
    rw [Set.ncard_coe_finset] at nc
    dsimp only [q,residueSize]
    exact_mod_cast nc
  change (∑ t ∈ F, ∑ W, cost (t,W)) ≤ 17*q^6
  rw [← Finset.sum_product]
  calc
    _ ≤ ∑ p ∈ G, (q+if p ∈ X then q^2 else 0) := Finset.sum_le_sum point
    _ = (G.card:ℝ)*q+((G.filter (· ∈ X)).card:ℝ)*q^2 := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]; simp [nsmul_eq_mul]
    _ ≤ (6*q^5)*q+(11*q^4)*q^2 := add_le_add (mul_le_mul_of_nonneg_right cG qp)
      (mul_le_mul_of_nonneg_right cX (sq_nonneg _))
    _ = _ := by ring

end DimensionGrowth
