/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars

/-! The zero inverse-difference contribution of the nine-variable fourth-moment argument. The ordinary
and opposite pairs of denominators both reduce to the same binary polar
incidence. The bound is uniform over every odd finite field. -/

@[expose] public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

abbrev MomentTriple (k : Type) := Vec k 3 × Vec k 3 × Vec k 3

def momentTail (x : Vec k 3) : Vec k 2 := ![x 1,x 2]

def inverseBinaryTensor (x : Vec k 3) : Vec k 3 :=
  (x 0)⁻¹ • binaryMomentValue (momentTail x)

def momentTensorDifference (a b c : Vec k 3) : Vec k 3 :=
  inverseBinaryTensor a + inverseBinaryTensor b - inverseBinaryTensor c - inverseBinaryTensor (a+b-c)

def binaryMomentMatches (M : Matrix (Fin m) (Fin 3) k) : Set (MomentTriple k) :=
  {t | let (a,b,c) := t
       a 0 ≠ 0 ∧ b 0 ≠ 0 ∧ c 0 ≠ 0 ∧ (a+b-c) 0 ≠ 0 ∧
       signedDifference (fun z ↦ (z 0)⁻¹) a b c = 0 ∧ M.mulVec (momentTensorDifference a b c) = 0}

private theorem momentTail_fourth (a b c : Vec k 3) :
    momentTail (a+b-c) = momentTail a + momentTail b - momentTail c := by
  funext j; fin_cases j <;> rfl

omit [Field k] in
private theorem momentVector_ext {a b : Vec k 3} (h : a 0 = b 0) (tail : momentTail a = momentTail b) : a=b := by
  funext j
  fin_cases j
  · exact h
  · exact congrFun tail 0
  · exact congrFun tail 1

/-- Once the sum of two nonzero denominators and their reciprocal sum
agree, either the sum vanishes or the unordered pair is determined. -/
theorem momentDenominator_alternatives {a b c : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : a+b-c ≠ 0) (eq : a⁻¹+b⁻¹-c⁻¹-(a+b-c)⁻¹ = 0) :
    a+b=0 ∨ c=a ∨ c=b := by
  field_simp [ha,hb,hc,hd] at eq
  have prod : (a+b)*((c-a)*(c-b)) = 0 := by linear_combination -eq
  simpa [mul_eq_zero,sub_eq_zero] using prod

private theorem alignedTensor (a b c : Vec k 3) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0)
    (hc : c 0 = a 0) :
    let u := momentTail a
    let v := momentTail b
    let w := momentTail c
    binaryMomentPolar (u-w) (b 0 • (u+w) - a 0 • (v+(u+v-w))) =
      (2*a 0*b 0) • momentTensorDifference a b c := by
  dsimp only
  funext i
  fin_cases i <;>
    simp [momentTensorDifference,inverseBinaryTensor,momentTail_fourth,binaryMomentValue,binaryMomentPolar,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hc] <;> field_simp <;> ring

private theorem oppositeTensor (a b c : Vec k 3) (ha : a 0 ≠ 0) (hc : c 0 ≠ 0)
    (hb : b 0 = -a 0) :
    let u := momentTail a
    let v := momentTail b
    let w := momentTail c
    binaryMomentPolar (u+v) (c 0 • (u-v) - a 0 • (w-(u+v-w))) =
      (2*a 0*c 0) • momentTensorDifference a b c := by
  dsimp only
  funext i
  fin_cases i <;>
    simp [momentTensorDifference,inverseBinaryTensor,momentTail_fourth,binaryMomentValue,binaryMomentPolar,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hb] <;> field_simp <;> ring

private def alignedParameters (t : MomentTriple k) :=
  let (a,b,c) := t
  let u := momentTail a
  let v := momentTail b
  let w := momentTail c
  ((a 0,b 0,u+v),(u-w,b 0 • (u+w) - a 0 • (v+(u+v-w))))

private def oppositeParameters (t : MomentTriple k) :=
  let (a,b,c) := t
  let u := momentTail a
  let v := momentTail b
  let w := momentTail c
  ((a 0,c 0,u),(u+v,c 0 • (u-v) - a 0 • (w-(u+v-w))))

private theorem alignedParameters_injective (two : (2:k) ≠ 0) :
    Set.InjOn (alignedParameters (k := k)) {t | t.1 0 + t.2.1 0 ≠ 0 ∧ t.2.2 0 = t.1 0} := by
  rintro ⟨a,b,c⟩ ⟨sum,align⟩ ⟨a',b',c'⟩ ⟨_,align'⟩ eq
  obtain ⟨⟨a₀,b₀,tot⟩,diff,pol⟩ := (show
    ((a 0 = a' 0) ∧ b 0 = b' 0 ∧ _) ∧ _ ∧ _ by simpa only [alignedParameters,Prod.mk.injEq] using eq)
  have ax : momentTail a = momentTail a' := by
    funext j
    have t := congrFun tot j
    have d := congrFun diff j
    have r := congrFun pol j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← a₀,← b₀] at t d r
    apply mul_left_cancel₀ (mul_ne_zero two sum)
    linear_combination r + (2*a 0)*t + (a 0+b 0)*d
  have bx : momentTail b = momentTail b' := add_left_cancel (ax ▸ tot)
  have cx : momentTail c = momentTail c' := sub_right_inj.mp (ax ▸ diff)
  exact Prod.ext (momentVector_ext a₀ ax)
    (Prod.ext (momentVector_ext b₀ bx) (momentVector_ext (align.trans (a₀.trans align'.symm)) cx))

private theorem oppositeParameters_injective (two : (2:k) ≠ 0) :
    Set.InjOn (oppositeParameters (k := k)) {t | t.1 0 ≠ 0 ∧ t.2.1 0 = -t.1 0} := by
  rintro ⟨a,b,c⟩ ⟨na,opp⟩ ⟨a',b',c'⟩ ⟨_,opp'⟩ eq
  obtain ⟨⟨a₀,c₀,ax⟩,tot,pol⟩ := (show
    ((a 0 = a' 0) ∧ c 0 = c' 0 ∧ _) ∧ _ ∧ _ by simpa only [oppositeParameters,Prod.mk.injEq] using eq)
  have bx : momentTail b = momentTail b' := add_left_cancel (ax ▸ tot)
  have cx : momentTail c = momentTail c' := by
    funext j
    have r := congrFun pol j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← a₀,← c₀,← ax,← bx] at r
    apply mul_left_cancel₀ (mul_ne_zero two na)
    linear_combination -r
  exact Prod.ext (momentVector_ext a₀ ax) (Prod.ext
    (momentVector_ext (opp.trans ((congrArg Neg.neg a₀).trans opp'.symm)) bx) (momentVector_ext c₀ cx))

private def exchangeLast (t : MomentTriple k) : MomentTriple k := (t.1,t.2.1,t.1+t.2.1-t.2.2)

private theorem exchange_matches (M : Matrix (Fin m) (Fin 3) k) {t : MomentTriple k}
    (h : t ∈ binaryMomentMatches M) : exchangeLast t ∈ binaryMomentMatches M := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hb,hc,hd,inv,tensor⟩ := h
  have fourth : a+b-(a+b-c)=c := sub_sub_cancel _ _
  refine ⟨ha,hb,hd,by simpa only [fourth] using hc,?_,?_⟩
  · simpa only [exchangeLast,signedDifference,fourth,sub_right_comm] using inv
  · simpa only [exchangeLast,momentTensorDifference,fourth,sub_right_comm] using tensor

/-- There are at most 18 q⁶ additive quadruples with zero reciprocal
difference and matching binary outputs. All four denominators are nonzero. -/
theorem binaryMomentMatches_count [Fintype k] (M : Matrix (Fin m) (Fin 3) k)
    (two : (2:k) ≠ 0) (rank : 2 ≤ M.rank) :
    (binaryMomentMatches M).ncard ≤ 18 * Fintype.card k ^ 6 := by
  classical
  let S := binaryMomentMatches M
  let A := {t ∈ S | t.1 0+t.2.1 0 ≠ 0 ∧ t.2.2 0 = t.1 0}
  let O := {t ∈ S | t.2.1 0 = -t.1 0}
  let P := {z : Vec k 2 × Vec k 2 | M.mulVec (binaryMomentPolar z.1 z.2) = 0}
  let target := (Set.univ : Set (k × k × Vec k 2)) ×ˢ P
  have size : target.ncard ≤ 6*Fintype.card k^6 := by
    rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ (Fintype.card k*(Fintype.card k*Fintype.card k^2))*(6*Fintype.card k^2) :=
        Nat.mul_le_mul_left _ (binaryMomentPolar_count M two rank)
      _ = _ := by ring
  have align : A.ncard ≤ 6*Fintype.card k^6 := by
    apply le_trans _ size
    apply Set.ncard_le_ncard_of_injOn (s := A) (t := target) alignedParameters _
      ((alignedParameters_injective two).mono (fun _ h ↦ h.2))
    rintro ⟨a,b,c⟩ ⟨⟨ha,hb,_,_,_,tensor⟩,_,hc⟩
    refine ⟨Set.mem_univ _,?_⟩
    change M.mulVec (binaryMomentPolar _ _) = 0
    dsimp only [alignedParameters]
    rw [alignedTensor a b c ha hb hc,Matrix.mulVec_smul,tensor,smul_zero]
  have opp : O.ncard ≤ 6*Fintype.card k^6 := by
    have incl : O ⊆ {t : MomentTriple k | t.1 0 ≠ 0 ∧ t.2.1 0 = -t.1 0} := by
      rintro ⟨a,b,c⟩ ⟨h,e⟩
      exact ⟨h.1,e⟩
    apply le_trans _ size
    apply Set.ncard_le_ncard_of_injOn (s := O) (t := target) oppositeParameters _
      ((oppositeParameters_injective two).mono incl)
    rintro ⟨a,b,c⟩ ⟨⟨ha,_,hc,_,_,tensor⟩,hb⟩
    refine ⟨Set.mem_univ _,?_⟩
    change M.mulVec (binaryMomentPolar _ _) = 0
    dsimp only [oppositeParameters]
    rw [oppositeTensor a b c ha hc hb,Matrix.mulVec_smul,tensor,smul_zero]
  have sub : S ⊆ (A ∪ exchangeLast '' A) ∪ O := by
    rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc,hd,inv,_⟩ := (show (a,b,c) ∈ binaryMomentMatches M from h)
    by_cases s : a 0+b 0 = 0
    · exact Or.inr ⟨h,eq_neg_of_add_eq_zero_right s⟩
    have alt := momentDenominator_alternatives ha hb hc hd inv
    rcases alt.resolve_left s with first | second
    · exact Or.inl (Or.inl ⟨h,s,first⟩)
    · apply Or.inl ∘ Or.inr
      refine ⟨exchangeLast (a,b,c),⟨exchange_matches M h,s,?_⟩,?_⟩
      · change a 0+b 0-c 0 = a 0
        rw [second,add_sub_cancel_right]
      · simp [exchangeLast]
  calc
    S.ncard ≤ ((A ∪ exchangeLast '' A) ∪ O).ncard := Set.ncard_le_ncard sub
    _ ≤ (A.ncard + (exchangeLast '' A).ncard) + O.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 18*Fintype.card k^6 := by
      have img : (exchangeLast '' A).ncard ≤ A.ncard := Set.ncard_image_le
      omega

end DimensionGrowth
