/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientWeights
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBaseWeights

/-! The five independent heaviest partials in the singular five-space
alternative cannot all be multiples of a single light coordinate. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The four light rows cost at most `23/19` once deleting the largest
weight costs more than `75/19`. This uses independence of five partials. -/
theorem fiveSingleLineFinite_fourRowWeight {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) (weights : normalWeights G w)
    (p : Fin 9) (largest : ∀ j,w j≤w p) (expensive : 75/19<∑ i ∈ Finset.univ.erase p,w i)
    (heavy : 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 4)) :
    (∑ i : Fin 4,w (Tuple.sort w (i.castAdd 5)))≤23/19 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have sorted : Monotone u := Tuple.monotone_sort w
  let top (i : Fin 5) := σ (Fin.natAdd 4 i)
  have dim := partials_rank rank top (σ.injective.comp (Fin.natAdd_injective 5 4))
  have pre (i : Fin 9) : u (σ.symm i)=w i := congrArg w (σ.apply_symm_apply i)
  change 1<u 0+2*u 4 at heavy
  have transverse : 2*u 1+u 4≤1 := by
    by_contra! excess
    let s (l : Fin 4) := quadraticMonomialIndex (σ 0) (σ (l.castAdd 5))
    have cover (a : Fin 5) (i j : Fin 9) (cost : w i+w j+w (top a)≤1) : ∃ l,quadraticMonomialIndex i j=s l := by
      have t : u 4≤w (top a) := sorted (show (4:Fin 9)≤Fin.natAdd 4 a by change 4≤4+a.val;omega)
      have least (j : Fin 9) := (sorted (Fin.zero_le (σ.symm j))).trans_eq (pre j)
      have index (i j : Fin 9) (affordable : w i+w j+w (top a)≤1) : (σ.symm i).val<4 := by
        by_contra! ge
        have hi := (sorted (show (4:Fin 9)≤σ.symm i from ge)).trans_eq (pre i)
        linarith [least j]
      have origin : i=σ 0 ∨ j=σ 0 := by
        by_contra! ne
        have low (h) (hh : h≠σ 0) : u 1≤w h := by
          have n : σ.symm h≠0 := fun eq ↦ hh ((σ.apply_symm_apply h).symm.trans (congrArg σ eq))
          exact (sorted (Fin.pos_iff_ne_zero.mpr n)).trans_eq (pre h)
        linarith [low i ne.1,low j ne.2]
      rcases origin with hi|hj
      · refine ⟨⟨(σ.symm j).val,index j i (by linarith)⟩,?_⟩
        change quadraticMonomialIndex i j=quadraticMonomialIndex (σ 0) (σ (σ.symm j))
        rw [hi,σ.apply_symm_apply]
      · refine ⟨⟨(σ.symm i).val,index i j cost⟩,?_⟩
        change quadraticMonomialIndex i j=quadraticMonomialIndex (σ 0) (σ (σ.symm i))
        rw [hj,σ.apply_symm_apply]; exact add_comm ..
    have incl := partials_in_span hom weights top s cover
    have finite : Module.Finite k (quadraticSpan k s) := Module.Finite.span_of_finite k (Set.finite_range _)
    have le := (Submodule.finrank_mono incl).trans (finrank_range_le_card _)
    rw [dim] at le
    norm_num at le
  have first : u 0+u 2+u 5≤1 := nineVariable_binaryPartialWeights hom rank weights
  have other : u 0+u 1+u 7≤1 := cubicPartial_weightTriple (m:=7) hom rank weights
  have last : w p=u 8 := le_antisymm (((pre p).symm.trans_le
    (sorted (show σ.symm p≤(8:Fin 9) from Fin.le_last _)))) (largest _)
  have total : (∑ i,w i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8 := by
    rw [←Equiv.sum_comp σ w];simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  have del := Finset.univ.sum_erase_add w (Finset.mem_univ p)
  rw [last,total] at del
  have positive : 0≤u 0 := (weights.1 _).1
  have h34 : u 3≤u 4 := sorted (by decide : (3:Fin 9)≤4)
  have h67 : u 6≤u 7 := sorted (by decide : (6:Fin 9)≤7)
  have small : u 1≤4/19 := by linarith only [expensive,del,first,other,positive,transverse,h34,h67]
  simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
  change u 0+u 1+u 2+u 3≤23/19
  linarith only [small,first,sorted (show (3:Fin 9)≤5 by decide)]

end DimensionGrowth
