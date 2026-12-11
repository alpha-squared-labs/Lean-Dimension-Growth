/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundComparison
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankWitnessDescent
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSixSpaceDescent
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightUniqueSixSpace

/-! The geometric normal form forces minimum rank three over the residue
field. A homogeneous fourth minor finds a rank-four witness there as well. -/
public noncomputable section
open Module Matrix
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

theorem ground_tangent_ranks [Fintype k] [NeZero (2:Alg k)] (char : 3<ringChar k)
    (P : Pencil k 6) (Q : Pencil (Alg k) 2) (reg : Q.regular)
    (all : ∀ t,t≠0 → Q.matrix t≠0) (r : Vec (Alg k) 2 ≃ₗ[Alg k] Vec (Alg k) 2)
    (e d : Vec (Alg k) 6 ≃ₗ[Alg k] Vec (Alg k) 6)
    (mat : ∀ t x,d (geometricMember P t *ᵥ x)=tangentMatrix (r t) (Q.matrix (r t)) *ᵥ e x) :
    P.minRank 3 ∧ ∃ p,4≤(P.matrix p).rank := by
  let E := Alg k
  let ι := algebraMap k E
  have compare (t : Vec E 2) (nt : r t≠0) : 2+(Q.matrix (r t)).rank≤(geometricMember P t).rank := by
    let A := geometricMember P t
    let B := tangentMatrix (r t) (Q.matrix (r t))
    have ranges : A.mulVecLin.range.map d.toLinearMap=B.mulVecLin.range := by
      apply le_antisymm
      · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨e x,(mat t x).symm⟩
      · rintro _ ⟨z,rfl⟩
        obtain ⟨x,rfl⟩ := e.surjective z
        exact ⟨A *ᵥ x,⟨x,rfl⟩,mat t x⟩
    have rank : B.rank=A.rank := by
      rw [←finrank_range_mulVecLin,←ranges,d.finrank_map_eq,finrank_range_mulVecLin]
    exact (tangential_rank (r t) nt _ ((Q.sym₀.smul _).add (Q.sym₁.smul _))).trans_eq rank
  constructor
  · intro s ns
    let t := extendVec ι s
    have nt : r t≠0 := by
      apply r.map_ne_zero_iff.mpr
      intro z
      apply ns
      exact funext fun i ↦ ι.injective ((congrFun z i).trans ι.map_zero.symm)
    have high : 3≤(geometricMember P t).rank :=
      (Nat.add_le_add_left (minRank_of_nonzero Q all _ nt) 2).trans (compare t nt)
    have eq : geometricMember P t=(P.matrix s).map ι := by
      ext i j
      change ι (s 0)*ι (P.M₀ i j)+ι (s 1)*ι (P.M₁ i j)=ι (s 0*P.M₀ i j+s 1*P.M₁ i j)
      rw [map_add,map_mul,map_mul]
    rw [eq,flagFrame_rank_iff_minor] at high
    obtain ⟨a,b,nz⟩ := high
    apply (flagFrame_rank_iff_minor _ 3).mpr
    exact ⟨a,b,fun z ↦ nz ((ι.map_det ((P.matrix s).submatrix a b)).symm.trans ((congrArg ι z).trans ι.map_zero))⟩
  · obtain ⟨u,det⟩ := reg
    have nu : u≠0 := by rintro rfl; simp [Pencil.matrix] at det
    obtain ⟨t,rt⟩ := r.surjective u
    have peak := compare t (rt ▸ nu)
    rw [rt,rank_of_det_ne_zero det,Fintype.card_fin] at peak
    apply P.rankWitness_of_extension 4 _ t peak
    rw [Cardinal.mk_fintype]
    exact_mod_cast (show 4≤Fintype.card k from char.trans_le (Nat.le_of_dvd Fintype.card_pos
      ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))))

end DimensionGrowth.MovingEightPair
