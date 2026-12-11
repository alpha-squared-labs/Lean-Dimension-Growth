/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilFrameProjection
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilCrossCoordinates

/-! All coefficients and weights used in the rank-five moving
calculation, extracted from one prescribed arithmetic quotient frame. -/

public noncomputable section
open Module Submodule Matrix
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {e s f : ℕ}

/-- Consecutive geometric coordinates of the normal, cross,
residual and radical spaces and their original assigned weights. -/
structure WeightedCoordinates (P : Pencil k 6) (W D : Submodule k (Vec k 6)) (e s f : ℕ) (w : Vec ℝ 8) where
  t : Fin 2 → Vec k 2
  z : Fin e → Vec k 6
  x : Fin s → Vec k 6
  b : Basis (Fin f) k W
  u : Vec ℝ 2
  h : Vec ℝ e
  d : Vec ℝ s
  a : Vec ℝ f
  normalIndependent : LinearIndependent k t
  crossIndependent : LinearIndependent k z
  crossDisjoint : Disjoint (span k (Set.range z)) D
  crossSpan : span k (Set.range z) ⊔ D=⊤
  residualIndependent : LinearIndependent k x
  residualDisjoint : Disjoint (span k (Set.range x)) W
  residualSpan : span k (Set.range x) ⊔ W=D
  totalWeight : (∑ i,w i)=(∑ i,u i)+(∑ i,h i)+(∑ i,d i)+(∑ i,a i)
  normalNonneg : ∀ i,0≤u i
  radicalBound : ∀ i,a i≤Finset.univ.sup' Finset.univ_nonempty w
  crossWeight : ∀ i j l,z j ⬝ᵥ (P.matrix (t i)) *ᵥ (b l : Vec k 6)≠0 → u i+h j+a l≤1
  residualWeight : ∀ i j l,x j ⬝ᵥ (P.matrix (t i)) *ᵥ x l≠0 → u i+d j+d l≤1

theorem weightedCoordinates_exists [CharZero k] (P : Pencil k 6) {G : Poly k 8}
    (hom : G.IsHomogeneous 3) (model : P.hasModel G) (w : Vec ℝ 8) (weights : normalWeights G w)
    (W D : Submodule k (Vec k 6)) (inc : W≤D) (width : e+s+f=6) (dimD : finrank k D=s+f)
    (dimW : finrank k W=f) : Nonempty (WeightedCoordinates P W D e s f w) := by
  obtain ⟨E,σ,v,value,support,gen,tan,dd,ww⟩ := P.weightedModelFrame model w W D inc
  let T := pencilSegmentIndex (n:=8) 0 2 (by decide)
  let Z := pencilSegmentIndex (n:=8) 2 e (by omega)
  let X := pencilSegmentIndex (n:=8) (2+e) s (by omega)
  let B := pencilSegmentIndex (n:=8) (2+e+s) f (by omega)
  have tw : 2+e+s+f=8 := by omega
  have cutD : columnTailSpan v (2+e)=pencilTangentLift E D := by
    convert dd using 2
    omega
  have cutW : columnTailSpan v (2+e+s)=pencilTangentLift E W := by
    convert ww using 2
    omega
  obtain ⟨nind,ndis,_⟩ := pencilSegment_complement v gen 0 2 (by decide)
  change Disjoint (span k (Set.range (v ∘ T))) (columnTailSpan v 2) at ndis
  rw [tan] at ndis
  have normal := pencilNormalProjection_segment E (v ∘ T) nind ndis
  obtain ⟨cind,cdis,csum⟩ := pencilSegment_complement v gen 2 e (by omega)
  rw [cutD] at cdis
  rw [cutD,tan] at csum
  obtain ⟨czero,ci,cd,cs⟩ := pencilTangentProjection_segment E D ⊤ (v ∘ Z) cind cdis csum
  obtain ⟨rind,rdis,rsum⟩ := pencilSegment_complement v gen (2+e) s (by omega)
  rw [cutW] at rdis
  rw [cutW,cutD] at rsum
  obtain ⟨rzero,ri,rd,rs⟩ := pencilTangentProjection_segment E W D (v ∘ X) rind rdis rsum
  obtain ⟨bind,bspan⟩ := pencilTailBasis v gen (2+e+s) f tw
  rw [cutW] at bspan
  have empty : pencilTangentLift E ⊥=⊥ := Submodule.map_bot _
  obtain ⟨bzero,bi,_,bs⟩ := pencilTangentProjection_segment E ⊥ W (v ∘ B) bind
    (by rw [empty]; exact disjoint_bot_right) (by rw [empty,sup_bot_eq]; exact bspan)
  rw [sup_bot_eq] at bs
  let b' (i : Fin f) : W := ⟨(E (v (B i))).1,bs ▸ subset_span (Set.mem_range_self i)⟩
  have bib : LinearIndependent k b' := LinearIndependent.of_comp W.subtype bi
  let b := basisOfLinearIndependentOfCardEqFinrank' b' bib ((Fintype.card_fin f).trans dimW.symm)
  have beq (l : Fin f) : (b l : Vec k 6)=(E (v (B l))).1 := by simp [b,b',coe_basisOfLinearIndependentOfCardEqFinrank']
  let u := w ∘ σ
  refine ⟨⟨_,_,_,b,u ∘ T,u ∘ Z,u ∘ X,u ∘ B,normal,ci,cd,cs,ri,rd,rs,?_,?_,?_,?_,?_⟩⟩
  · exact (Equiv.sum_comp σ w).symm.trans (pencilSegment_weightSum u 2 e s f tw)
  · exact fun i ↦ (weights.1 _).1
  · exact fun i ↦ Finset.le_sup' w (Finset.mem_univ _)
  · intro i j l hit
    rw [beq] at hit
    exact P.model_pairingWeight hom E.toLinearMap value weights _ _ _ (czero j) (bzero l) (support (T i))
      (support (Z j)) (support (B l)) hit
  · intro i j l hit
    exact P.model_pairingWeight hom E.toLinearMap value weights _ _ _ (rzero j) (rzero l) (support (T i))
      (support (X j)) (support (X l)) hit

end DimensionGrowth.Pencil
