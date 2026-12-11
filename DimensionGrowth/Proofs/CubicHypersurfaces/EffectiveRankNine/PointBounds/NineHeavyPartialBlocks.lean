/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilDirections

/-! After removing maximal linear singular components, the twelve-coordinate
problem has either the complete binary quadratic system in three partials,
or four independent partials in three variables. The coordinates below
are those of the same ground-field quotient used in the count. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def nineBinaryHeavyPartials {k : Type} [Field k] (G : Poly k 9) (σ : Equiv.Perm (Fin 9)) : Prop :=
  Submodule.span k (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G)) =
    Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1)))

def nineTernaryHeavyPartials {k : Type} [Field k] (G : Poly k 9) (σ : Equiv.Perm (Fin 9)) : Prop :=
  let P (i : Fin 4) := pderiv (σ (Fin.natAdd 5 i)) G
  LinearIndependent k P ∧ ∀ i, ∀ a ∈ (P i).support, ∃ j l : Fin 3,
    a=quadraticMonomialIndex (σ (j.castAdd 6)) (σ (l.castAdd 6))

private theorem partialPair_below {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) {b c i : Fin 9}
    (order : b ≤ i) (excess : 1 < w (Tuple.sort w 0)+w (Tuple.sort w c)+w (Tuple.sort w b))
    {a : Fin 9 →₀ ℕ} (ha : a ∈ (pderiv (Tuple.sort w i) G).support) :
    ∃ j l : Fin 9, j<c ∧ l<c ∧ a=quadraticMonomialIndex (Tuple.sort w j) (Tuple.sort w l) := by
  let σ := Tuple.sort w
  let u := w ∘ σ
  have sorted : Monotone u := Tuple.monotone_sort w
  obtain ⟨j,l,eq,cost⟩ := cubicPartial_weightedPair hom weights (σ i) a ha
  have unsort (z : Fin 9) : u (σ.symm z)=w z := congrArg w (σ.apply_symm_apply z)
  have below (v z : Fin 9) (pair : w v+w z+w (σ i)≤1) : σ.symm v<c := by
    by_contra! high
    have lo := (sorted (Fin.zero_le (σ.symm z))).trans_eq (unsort z)
    have up := (sorted high).trans_eq (unsort v)
    have hi := sorted order
    change 1 < u 0+u c+u b at excess
    change w v+w z+u i≤1 at pair
    linarith
  refine ⟨σ.symm j,σ.symm l,below j l cost,below l j (by linarith),?_⟩
  change a=quadraticMonomialIndex (σ (σ.symm j)) (σ (σ.symm l))
  simpa only [Equiv.apply_symm_apply] using eq

private theorem nineBinaryPartials_of_weight {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) (weights : normalWeights G w)
    (hit : 1<w (Tuple.sort w 0)+w (Tuple.sort w 2)+w (Tuple.sort w 6)) :
    nineBinaryHeavyPartials G (Tuple.sort w) := by
  classical
  let σ := Tuple.sort w
  let top (p : Fin 3) := σ (Fin.natAdd 6 p)
  let P (p : Fin 3) := pderiv (top p) G
  let Y := Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1)))
  have incl : Submodule.span k (Set.range P) ≤ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    rw [(P p).as_sum]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨j,l,lj,ll,eq⟩ := partialPair_below hom weights
      (show (6:Fin 9) ≤ Fin.natAdd 6 p by change 6≤6+p.val; omega) hit ha
    have two (i : Fin 9) (below : i<2) : i=0 ∨ i=1 := by omega
    obtain ⟨i,mono⟩ : ∃ i : Fin 3, monomial a (1:k)=binaryQuadraticBasis k (σ 0) (σ 1) i := by
      rcases two j lj with rfl|rfl <;> rcases two l ll with rfl|rfl
      · exact ⟨0,congrArg (fun d ↦ monomial d (1:k)) eq⟩
      · exact ⟨1,congrArg (fun d ↦ monomial d (1:k)) eq⟩
      · exact ⟨1,congrArg (fun d ↦ monomial d (1:k)) (eq.trans (add_comm ..))⟩
      · exact ⟨2,congrArg (fun d ↦ monomial d (1:k)) eq⟩
    have mem := Y.smul_mem ((P p).coeff a)
      (show binaryQuadraticBasis k (σ 0) (σ 1) i∈Y from Submodule.subset_span (Set.mem_range_self i))
    simpa only [← mono,smul_monomial,smul_eq_mul,mul_one] using mem
  have all : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have independent := all.comp top (σ.injective.comp (Fin.natAdd_injective 3 6))
  have dim : finrank k (Submodule.span k (Set.range P))=3 :=
    (finrank_span_eq_card independent).trans (Fintype.card_fin _)
  have : Module.Finite k Y := Module.Finite.span_of_finite k (Set.finite_range _)
  have upper : finrank k Y ≤ 3 := (finrank_range_le_card (binaryQuadraticBasis k (σ 0) (σ 1))).trans_eq
    (Fintype.card_fin _)
  exact Submodule.eq_of_le_of_finrank_le incl (upper.trans_eq dim.symm)

/-- Explicit alternative for the sorted essential equation. In both cases
the three largest weights exceed 18/19. In the ternary case the fourth
largest exceeds 17/19, while the three base weights are below 1/19. -/
theorem nineHeavy_partialBlocks {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) (weights : normalWeights G w)
    (p : Fin 9) (largest : ∀ i,w i≤w p) (expensive : 75/19<∑ i ∈ Finset.univ.erase p,w i)
    (noFive : w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1) :
    let σ := Tuple.sort w
    let u := w ∘ σ
    17/38<u 3 ∧ 18/19<u 6 ∧
      (nineBinaryHeavyPartials G σ ∨ (u 2<1/19 ∧ 17/19<u 5 ∧ nineTernaryHeavyPartials G σ)) := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have sorted : Monotone u := Tuple.monotone_sort w
  have last : w p=u 8 := (le_antisymm
    (((congrArg w (σ.apply_symm_apply p)).symm.trans_le
      (sorted (show σ.symm p≤(8:Fin 9) from Fin.le_last _)))) (largest _))
  have total : (∑ i,w i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8 := by
    rw [← Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  have del := Finset.univ.sum_erase_add w (Finset.mem_univ p)
  rw [last,total] at del
  have zero : 0 ≤ u 0 := (weights.1 _).1
  have unit : u 6 ≤ 1 := (weights.1 _).2
  have three : u 3 ≤ u 4 := sorted (by decide : (3:Fin 9)≤4)
  have four : u 4 ≤ 1/2 := by change u 0+2*u 4≤1 at noFive; linarith only [zero,noFive]
  have first : u 0+u 2+u 5≤1 := nineVariable_binaryPartialWeights hom rank weights
  have other : u 0+u 1+u 7≤1 := cubicPartial_weightTriple (m:=7) hom rank weights
  have middle : 17/38<u 3 := by linarith only [expensive,del,zero,four,unit,first,other]
  have top : 18/19<u 6 := by linarith only [expensive,del,zero,four,three,first,other]
  refine ⟨middle,top,?_⟩
  by_cases binary : 1<u 0+u 2+u 6
  · exact Or.inl (nineBinaryPartials_of_weight hom rank weights binary)
  have small : u 2<1/19 := by linarith only [zero,top,le_of_not_gt binary]
  have fourth : 17/19<u 5 := by linarith only [expensive,del,small,other,three,four,unit]
  have all : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  refine Or.inr ⟨small,fourth,?_⟩
  let heavy (i : Fin 4) : Fin 9 := σ (Fin.natAdd 5 i)
  have injective : Function.Injective heavy := σ.injective.comp (Fin.natAdd_injective 4 5)
  change LinearIndependent k (fun i : Fin 4 ↦ pderiv (heavy i) G) ∧ _
  refine ⟨all.comp heavy injective,?_⟩
  intro i a ha
  have cutoff : 1<u 0+u 3+u 5 := by linarith only [middle,zero,fourth]
  obtain ⟨j,l,jl,ll,eq⟩ := partialPair_below hom weights
    (show (5:Fin 9) ≤ Fin.natAdd 5 i by change 5≤5+i.val; omega) cutoff ha
  exact ⟨⟨j.val,jl⟩,⟨l.val,ll⟩,eq⟩

end DimensionGrowth
