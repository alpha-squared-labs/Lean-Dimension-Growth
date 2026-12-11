/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetRows
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelFiveLow
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! Union of level-five subrows. On either dense support the full
rational fibre has at most Q elements. Away from both supports the
two finite root bounds add. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

theorem determinantCosetLevelFiveProfile_union
    {P Q Z : ∀ (E : Type) [Field E], Mat E 3 → Mat E 3 → Prop}
    (cover : ∀ (E : Type) [Field E] (H A : Mat E 3), Z E H A → P E H A ∨ Q E H A)
    (p : determinantCosetLevelFiveProfile P) (q : determinantCosetLevelFiveProfile Q) :
    determinantCosetLevelFiveProfile Z := by
  obtain ⟨bp,dp,first⟩ := p
  obtain ⟨bq,dq,last⟩ := q
  refine ⟨bp+bq,dp+dq,?_⟩
  intro k E _ _ _ _ _ _ _ F U N model rank degree
  obtain ⟨S,T,cs,ds,ct,dt,bP⟩ := first k E F U N model rank degree
  obtain ⟨V,W,cv,dv,cw,dw,bQ⟩ := last k E F U N model rank degree
  refine ⟨S∪V,T∪W,complexity_union_add cs cv,zeroCentre_codim_union ds dv,
    complexity_union_add ct cw,zeroCentre_codim_union dt dw,?_⟩
  intro z A nz trace
  let x := extendVec (algebraMap k (Alg k)) z
  let H := U (front z)
  let R := residueSize k
  let sets (C : Mat E 3 → Mat E 3 → Prop) := Finset.univ.filter (fun t : k ↦ C H (A+t • N))
  have card : (sets (Z E)).card≤(sets (P E)).card+(sets (Q E)).card := by
    apply (Finset.card_le_card (t:=sets (P E)∪sets (Q E)) ?_).trans (Finset.card_union_le ..)
    intro t mem
    rcases cover E H (A+t • N) (Finset.mem_filter.mp mem).2 with s|s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)
  have pos : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have normalize (m : ℝ) : m*R^5/R=m*R^4 := by
    rw [show R^5=R^4*R by ring,←mul_assoc,mul_div_cancel_right₀ _ pos.ne']
  change ((sets (Z E)).card : ℝ)*R^5/R≤
    @ite ℝ (x∈S∪V) (Classical.propDecidable _) (((dp+dq:ℕ):ℝ)*R^4) 0+
    @ite ℝ (x∈T∪W) (Classical.propDecidable _) (R^5) 0
  rw [normalize]
  by_cases dense : x∈T∪W
  · simp only [dense,ite_true]
    have cap : ((sets (Z E)).card:ℝ)≤R := Nat.cast_le.mpr (sets (Z E)).card_le_univ
    apply (mul_le_mul_of_nonneg_right cap (pow_nonneg pos.le _)).trans
    rw [show R*R^4=R^5 by ring]
    apply le_add_of_nonneg_left
    split_ifs <;> positivity
  have outsideT : x∉T := fun h ↦ dense (Or.inl h)
  have outsideW : x∉W := fun h ↦ dense (Or.inr h)
  have pbound := bP z A nz trace
  have qbound := bQ z A nz trace
  change ((sets (P E)).card : ℝ)*R^5/R≤(if x∈S then (dp:ℝ)*R^4 else 0)+(if x∈T then R^5 else 0) at pbound
  change ((sets (Q E)).card : ℝ)*R^5/R≤(if x∈V then (dq:ℝ)*R^4 else 0)+(if x∈W then R^5 else 0) at qbound
  simp only [normalize,outsideT,outsideW,ite_false,add_zero] at pbound qbound
  simp only [dense,ite_false,add_zero,Nat.cast_add,add_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast card : ((sets (Z E)).card:ℝ)≤
    ((sets (P E)).card:ℝ)+((sets (Q E)).card:ℝ)) (pow_nonneg pos.le _)).trans
  rw [add_mul]
  apply (add_le_add pbound qbound).trans
  by_cases onS : x∈S <;> by_cases onV : x∈V <;> simp [onS,onV] <;> positivity

def determinantLevelFiveHigh {E : Type} [Field E] (H A : Mat E 3) : Prop :=
  (H.det≠0 ∧ ¬LinearIndependent E (![1,A*H,(A*H)^2] : Fin 3 → Mat E 3)) ∨
  (H.rank=2 ∧ ((∃ c : E, H*A*H=c • H) ∨ ((A*H).rank≤1 ∧ (A*H).trace=0)))

theorem determinantCosets_of_highLevelFive (descent : Claim.formsOfDeterminant)
    (estimate : Claim.matrixCorrelation)
    (high : determinantCosetLevelFiveProfile (fun _ _ H A ↦ determinantLevelFiveHigh H A)) :
    Claim.determinantCosets := by
  apply determinantCosets_of_levelFive descent estimate
  apply determinantCosetLevelFiveProfile_union
    (P:=fun _ _ H A ↦ determinantLevelFiveLow H A) (Q:=fun _ _ H A ↦ determinantLevelFiveHigh H A) _ _ high
  · intro E _ H A hit
    rcases hit with low|inv|two|one
    · exact Or.inl (Or.inl low)
    · exact Or.inr (Or.inl inv)
    · exact Or.inr (Or.inr two)
    · exact Or.inl (Or.inr one)
  · obtain ⟨b,low⟩ := determinantCoset_levelFiveLowRow
    refine ⟨b,2,?_⟩
    intro k E _ _ _ _ _ _ _ F U N model rank degree
    obtain ⟨S,T,cs,ds,ct,dt,estimate⟩ := low k E F U N model rank degree
    exact ⟨S,T,cs,ds,ct,dt,fun z A _ tr ↦ by simpa only [Nat.cast_ofNat] using estimate z A tr⟩

end DimensionGrowth
