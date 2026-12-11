/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentMatches

/-! The (y,z) quadruples for the single square output in the quadric-span count in effective rank nine.
The scalar denominator pair either agrees up to order or has zero sum.
In both cases the square matching equation is the product of two linear
coordinates. Its vanishing costs one power of the field size. -/

@[expose] public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k]

abbrev SquareBaseTriple (k : Type) := Vec k 2 × Vec k 2 × Vec k 2

def squareBaseMatches (k : Type) [Field k] : Set (SquareBaseTriple k) :=
  {t | let (a,b,c) := t
       a 0 ≠ 0 ∧ b 0 ≠ 0 ∧ c 0 ≠ 0 ∧ (a+b-c) 0 ≠ 0 ∧
       signedDifference (fun x ↦ (x 0)⁻¹) a b c = 0 ∧
       signedDifference (fun x ↦ x 1^2/x 0) a b c = 0}

private def aligned (t : SquareBaseTriple k) : (k × k) × k × (k × k) :=
  let (a,b,c) := t
  ((a 0,b 0),a 1+b 1,(a 1-c 1,b 0*(a 1+c 1)-a 0*(b 1+(a+b-c) 1)))

private def opposite (t : SquareBaseTriple k) : (k × k) × k × (k × k) :=
  let (a,b,c) := t
  ((a 0,c 0),a 1,(a 1+b 1,c 0*(a 1-b 1)-a 0*(c 1-(a+b-c) 1)))

omit [Field k] in
private theorem vec₂ {x y : Vec k 2} (h : x 0=y 0) (j : x 1=y 1) : x=y := by
  funext i; fin_cases i <;> assumption

private theorem aligned_inj (two : (2:k) ≠ 0) :
    Set.InjOn (aligned (k := k)) {t | t.1 0+t.2.1 0 ≠ 0 ∧ t.2.2 0=t.1 0} := by
  rintro ⟨a,b,c⟩ ⟨sum,align⟩ ⟨a',b',c'⟩ ⟨_,align'⟩ eq
  obtain ⟨⟨a₀,b₀⟩,s,d,r⟩ := (show ((a 0=a' 0) ∧ b 0=b' 0) ∧ _ ∧ _ ∧ _ by
    simpa only [aligned,Prod.mk.injEq,Pi.add_apply,Pi.sub_apply] using eq)
  rw [← a₀,← b₀] at r
  have a₁ : a 1=a' 1 := by
    apply mul_left_cancel₀ (mul_ne_zero two sum)
    linear_combination r + (2*a 0)*s + (a 0+b 0)*d
  exact Prod.ext (vec₂ a₀ a₁) (Prod.ext (vec₂ b₀ (add_left_cancel (a₁ ▸ s)))
    (vec₂ (align.trans (a₀.trans align'.symm)) (sub_right_inj.mp (a₁ ▸ d))))

private theorem opposite_inj (two : (2:k) ≠ 0) :
    Set.InjOn (opposite (k := k)) {t | t.1 0 ≠ 0 ∧ t.2.1 0 = -t.1 0} := by
  rintro ⟨a,b,c⟩ ⟨na,opp⟩ ⟨a',b',c'⟩ ⟨_,opp'⟩ eq
  obtain ⟨⟨a₀,c₀⟩,a₁,s,r⟩ := (show ((a 0=a' 0) ∧ c 0=c' 0) ∧ _ ∧ _ ∧ _ by
    simpa only [opposite,Prod.mk.injEq,Pi.add_apply,Pi.sub_apply] using eq)
  have b₁ := add_left_cancel (a₁ ▸ s)
  have c₁ : c 1=c' 1 := by
    rw [← a₀,← c₀,← a₁,← b₁] at r
    apply mul_left_cancel₀ (mul_ne_zero two na)
    linear_combination -r
  exact Prod.ext (vec₂ a₀ a₁) (Prod.ext (vec₂ (opp.trans ((congrArg Neg.neg a₀).trans opp'.symm)) b₁)
    (vec₂ c₀ c₁))

private abbrev axes (k : Type) [Field k] : Set (k × k) := {r | r.1*r.2=0}

private theorem axes_count [Fintype k] : (axes k).ncard ≤ 2*Fintype.card k := by
  have eq : axes k = ({0} : Set k) ×ˢ Set.univ ∪ Set.univ ×ˢ ({0} : Set k) := by
    ext ⟨x,y⟩; simp [axes,mul_eq_zero]
  rw [eq]
  exact (Set.ncard_union_le _ _).trans_eq (by simp [Set.ncard_prod,Nat.card_eq_fintype_card,two_mul])

private theorem aligned_axis {a b c : Vec k 2} (matchpoint : (a,b,c) ∈ squareBaseMatches k)
    (hc : c 0=a 0) : (aligned (a,b,c)).2.2 ∈ axes k := by
  obtain ⟨ha,hb,_,_,_,squares⟩ := matchpoint
  simp only [signedDifference,Pi.add_apply,Pi.sub_apply,hc,add_sub_cancel_left] at squares
  field_simp at squares
  change (a 1-c 1)*(b 0*(a 1+c 1) - a 0*(b 1+(a 1+b 1-c 1))) = 0
  linear_combination squares

private theorem opposite_axis {a b c : Vec k 2} (matchpoint : (a,b,c) ∈ squareBaseMatches k)
    (hb : b 0 = -a 0) : (opposite (a,b,c)).2.2 ∈ axes k := by
  obtain ⟨ha,_,hc,_,_,squares⟩ := matchpoint
  simp only [signedDifference,Pi.add_apply,Pi.sub_apply,hb,add_neg_cancel,zero_sub,div_neg] at squares
  field_simp at squares
  change (a 1+b 1)*(c 0*(a 1-b 1)-a 0*(c 1-(a 1+b 1-c 1)))=0
  linear_combination squares

private def exchangeSquare (t : SquareBaseTriple k) : SquareBaseTriple k :=
  (t.1,t.2.1,t.1+t.2.1-t.2.2)

private theorem square_exchange {a b c : Vec k 2} (h : (a,b,c) ∈ squareBaseMatches k) :
    exchangeSquare (a,b,c) ∈ squareBaseMatches k := by
  obtain ⟨ha,hb,hc,hd,r,s⟩ := h
  have fourth : a+b-(a+b-c)=c := sub_sub_cancel _ _
  exact ⟨ha,hb,hd,by simpa only [exchangeSquare,fourth] using hc,
    by simpa only [exchangeSquare,fourth,signedDifference,sub_right_comm] using r,
    by simpa only [exchangeSquare,fourth,signedDifference,sub_right_comm] using s⟩

private def alignedBase (k : Type) [Field k] : Set (SquareBaseTriple k) :=
  {t ∈ squareBaseMatches k | t.1 0+t.2.1 0 ≠ 0 ∧ t.2.2 0=t.1 0}
private def oppositeBase (k : Type) [Field k] : Set (SquareBaseTriple k) :=
  {t ∈ squareBaseMatches k | t.2.1 0 = -t.1 0}

private theorem square_base_cover : squareBaseMatches k ⊆
    (alignedBase k ∪ exchangeSquare '' alignedBase k) ∪ oppositeBase k := by
  rintro ⟨a,b,c⟩ h
  obtain ⟨ha,hb,hc,hd,inv,_⟩ := (show (a,b,c) ∈ squareBaseMatches k from h)
  by_cases s : a 0+b 0=0
  · exact Or.inr ⟨h,eq_neg_of_add_eq_zero_right s⟩
  rcases (momentDenominator_alternatives ha hb hc hd inv).resolve_left s with first | second
  · exact Or.inl (Or.inl ⟨h,s,first⟩)
  · refine Or.inl (Or.inr ⟨exchangeSquare (a,b,c),⟨square_exchange h,s,?_⟩,?_⟩)
    · change a 0+b 0-c 0=a 0; rw [second,add_sub_cancel_right]
    · simp [exchangeSquare]

/-- The base count for a single square output, before the remaining
coordinate and before taking absolute values in its two sums. -/
theorem squareMomentBase_count [Fintype k] (two : (2:k) ≠ 0) :
    (squareBaseMatches k).ncard ≤ 6 * Fintype.card k^4 := by
  let target := (Set.univ : Set (k×k)) ×ˢ (Set.univ : Set k) ×ˢ axes k
  have size : target.ncard ≤ 2*Fintype.card k^4 := by
    simp only [target,Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod]
    calc _ ≤ (Fintype.card k*Fintype.card k)*(Fintype.card k*(2*Fintype.card k)) :=
               Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ axes_count)
         _ = _ := by ring
  have alignedBound : (alignedBase k).ncard ≤ 2*Fintype.card k^4 := by
    apply le_trans _ size
    exact Set.ncard_le_ncard_of_injOn aligned (fun ⟨_,_,_⟩ h ↦ ⟨Set.mem_univ _,Set.mem_univ _,aligned_axis h.1 h.2.2⟩)
      ((aligned_inj two).mono (fun _ h ↦ h.2))
  have oppositeBound : (oppositeBase k).ncard ≤ 2*Fintype.card k^4 := by
    apply le_trans _ size
    refine Set.ncard_le_ncard_of_injOn opposite (fun ⟨_,_,_⟩ h ↦ ⟨Set.mem_univ _,Set.mem_univ _,opposite_axis h.1 h.2⟩)
      ((opposite_inj two).mono ?_)
    rintro ⟨a,b,c⟩ h
    exact ⟨h.1.1,h.2⟩
  have img : (exchangeSquare '' alignedBase k).ncard ≤ (alignedBase k).ncard := Set.ncard_image_le
  have first := Set.ncard_union_le (alignedBase k) (exchangeSquare '' alignedBase k)
  have total := Set.ncard_union_le (alignedBase k ∪ exchangeSquare '' alignedBase k) (oppositeBase k)
  exact (Set.ncard_le_ncard square_base_cover).trans (by omega)

/-- If the first y-sum is nonzero, prescribing the z-sum as a fixed
multiple of it saves a further full power of q. -/
theorem squareMomentBase_fixedSlope [Fintype k] (two : (2:k) ≠ 0) (r : k) :
    {t ∈ squareBaseMatches k | t.1 0+t.2.1 0 ≠ 0 ∧ t.1 1+t.2.1 1=r*(t.1 0+t.2.1 0)}.ncard ≤
      4*Fintype.card k^3 := by
  let A := {t ∈ alignedBase k | t.1 1+t.2.1 1=r*(t.1 0+t.2.1 0)}
  let U := {t ∈ squareBaseMatches k | t.1 0+t.2.1 0 ≠ 0 ∧ t.1 1+t.2.1 1=r*(t.1 0+t.2.1 0)}
  let target := (Set.univ : Set (k×k)) ×ˢ axes k
  let param (t : SquareBaseTriple k) := ((aligned t).1,(aligned t).2.2)
  have inj : Set.InjOn param A := by
    rintro ⟨a,b,c⟩ hx ⟨d,e,f⟩ hy eq
    apply aligned_inj two hx.1.2 hy.1.2
    have yp : (a 0,b 0) = (d 0,e 0) := congrArg Prod.fst eq
    exact Prod.ext yp (Prod.ext (hx.2.trans ((congrArg (fun s : k×k ↦ r*(s.1+s.2)) yp).trans hy.2.symm))
      (congrArg (fun p : (k×k) × (k×k) ↦ p.2) eq))
  have small : A.ncard ≤ 2*Fintype.card k^3 := by
    calc A.ncard ≤ target.ncard := Set.ncard_le_ncard_of_injOn param
           (fun ⟨_,_,_⟩ h ↦ ⟨Set.mem_univ _,aligned_axis h.1.1 h.1.2.2⟩) inj
         _ = (Fintype.card k * Fintype.card k)*(axes k).ncard := by simp [target,Set.ncard_prod,Nat.card_eq_fintype_card]
         _ ≤ _ := (Nat.mul_le_mul_left _ axes_count).trans_eq (by ring)
  have sub : U ⊆ A ∪ exchangeSquare '' A := by
    rintro ⟨a,b,c⟩ ⟨root,ns,sl⟩
    rcases square_base_cover root with (left | ⟨⟨x,y,z⟩,h,eq⟩) | right
    · exact Or.inl ⟨left,sl⟩
    · have ex : x = a := congrArg Prod.fst eq
      have ey : y = b := congrArg (fun t : SquareBaseTriple k ↦ t.2.1) eq
      exact Or.inr ⟨(x,y,z),⟨h,ex ▸ ey ▸ sl⟩,eq⟩
    · exact (ns (by change a 0+b 0=0; rw [show b 0 = -a 0 from right.2,add_neg_cancel])).elim
  have img : (exchangeSquare '' A).ncard ≤ A.ncard := Set.ncard_image_le
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans (by omega))

/-- When both coordinate sums vanish, imposing the two individual
slope conditions determines z₁ and z₃ from the two free denominators. -/
theorem squareMomentBase_twoSlopes [Fintype k] (r : k) :
    {t : SquareBaseTriple k | t.2.1 = -t.1 ∧ t.1 1=r*t.1 0 ∧ t.2.2 1=r*t.2.2 0}.ncard ≤
      Fintype.card k^2 := by
  let U := {t : SquareBaseTriple k | t.2.1 = -t.1 ∧ t.1 1=r*t.1 0 ∧ t.2.2 1=r*t.2.2 0}
  have inj : Set.InjOn (fun t : SquareBaseTriple k ↦ (t.1 0,t.2.2 0)) U := by
    rintro ⟨a,b,c⟩ ⟨neg,ha,hc⟩ ⟨a',b',c'⟩ ⟨neg',ha',hc'⟩ eq
    change b = -a at neg
    change b' = -a' at neg'
    subst b b'
    obtain ⟨a₀,c₀⟩ := Prod.mk.inj eq
    have ea : a = a' := vec₂ a₀ (ha.trans ((congrArg (r*·) a₀).trans ha'.symm))
    have ec : c = c' := vec₂ c₀ (hc.trans ((congrArg (r*·) c₀).trans hc'.symm))
    rw [ea,ec]
  simpa [Nat.card_eq_fintype_card,pow_two] using
    Set.ncard_le_ncard_of_injOn _ (fun x _ ↦ Set.mem_univ (x.1 0,x.2.2 0)) inj

end DimensionGrowth
