/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePlaneTrace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The displacement base for the two dense rank-two branches. The
matrix NH has rank one, trace zero and image in a fixed plane. Lifts
of NH have three coordinates, or two when H(NH) vanishes. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

theorem determinantRankTwo_normalRank (N H : Mat k 3) (high : 2≤N.rank) (rank : H.rank=2)
    (one : (N*H).rank=1) : N.rank=2 := by
  by_contra wrong
  have top : N.rank=Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    have := N.rank_le_width
    omega
  have unit := Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr top)
  rw [Matrix.rank_mul_eq_right_of_isUnit_det N H ((Matrix.isUnit_iff_isUnit_det N).mp unit),rank] at one
  contradiction

theorem determinantRankTwo_leadingDimensions (V : Vec k 8 →ₗ[k] Mat k 3) (inj : Function.Injective V)
    (N : Mat k 3) (high : 2≤N.rank) (orth : ∀ h, (N*V h).trace=0) (S : Set (Vec k 8))
    (complex : ∃ b,complexity S b) (ranks : ∀ h∈S, (V h).rank=2 ∧ (N*V h).rank=1) :
    dimAtMost S 6 ∧ ((∀ h∈S, V h*(N*V h)=0) → dimAtMost S 5) := by
  rcases S.eq_empty_or_nonempty with empty|⟨h₀,mem₀⟩
  · exact ⟨Or.inl empty,fun _ ↦ Or.inl empty⟩
  have two := determinantRankTwo_normalRank N (V h₀) high (ranks h₀ mem₀).1 (ranks h₀ mem₀).2
  let W := N.mulVecLin.range
  have plane : finrank k W≤2 := (N.finrank_range_mulVecLin.trans two).le
  let K := ternaryMatrixFrame k
  let G := K.symm.toLinearMap.comp ((LinearMap.mulLeft k N).comp V)
  let Z := K.symm '' {M : Mat k 3 | M.rank=1 ∧ (∀ b,M.col b∈W) ∧ M.trace=0}
  have base : dimAtMost Z 3 := determinantRankOne_planeTrace W plane K.symm.toLinearMap
  have inc (h : Vec k 8) (hs : h∈S) : G h∈Z :=
    ⟨N*V h,⟨(ranks h hs).2,fun b ↦ ⟨(V h).col b,rfl⟩,orth h⟩,rfl⟩
  have convert {h : Vec k 8} {y : Vec k 9} (freq : G h=y) : N*V h=K y :=
    (K.apply_symm_apply (N*V h)).symm.trans (congrArg K freq)
  have cap (D : Submodule k (Mat k 3)) : finrank k (D.comap V)≤finrank k D :=
    (Submodule.equivMapOfInjective V inj (D.comap V)).finrank_eq.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le ..))
  have left {x y : Vec k 8} {z : Vec k 9} (hx : G x=z) (hy : G y=z) : V (x-y)∈matrixLeftAnnihilator N := by
    apply (mem_matrixLeftAnnihilator _ _).mpr
    rw [map_sub,mul_sub,convert hx,convert hy,sub_self]
  constructor
  · apply determinantLinearFibre_dimension (d:=3) (e:=3) S complex G Z base inc
    intro y
    apply determinantAffineDifference_dimension _ ((matrixLeftAnnihilator N).comap V)
      ((cap _).trans (by rw [matrixLeftAnnihilator_finrank,two]))
    exact fun _ h _ j ↦ left h.2 j.2
  · intro kill
    apply determinantLinearFibre_dimension (d:=3) (e:=2) S complex G Z base inc
    intro y
    let T := {h : Vec k 8 | h∈S ∧ G h=y}
    rcases T.eq_empty_or_nonempty with empty|⟨h,hs,hy⟩
    · exact Or.inl empty
    let B := K y
    have br : B.rank=1 := (congrArg Matrix.rank (convert hy)).symm.trans (ranks h hs).2
    let D := matrixLeftAnnihilator N ⊓ matrixRightAnnihilator B
    have small : finrank k D≤2 := (determinantMixedAnnihilator_finrank N B).le.trans (by rw [br,two])
    apply determinantAffineDifference_dimension T (D.comap V) ((cap _).trans small)
    rintro x ⟨xs,xy⟩ w ⟨ws,wy⟩
    refine ⟨left xy wy,(mem_matrixRightAnnihilator _ _).mpr ?_⟩
    have xk : V x*B=0 := (congrArg (V x*·) (convert xy)).symm.trans (kill x xs)
    have wk : V w*B=0 := (congrArg (V w*·) (convert wy)).symm.trans (kill w ws)
    rw [map_sub,sub_mul,xk,wk,sub_self]

end DimensionGrowth
