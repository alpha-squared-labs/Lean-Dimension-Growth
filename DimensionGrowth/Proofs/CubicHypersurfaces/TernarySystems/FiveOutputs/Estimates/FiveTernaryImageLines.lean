/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates

/-! Intrinsic classification of projective lines on the closed image
of five ternary quadrics by the rank of their projection centre. -/

public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

/-- A full-rank centre admits no projective line in its projected
Veronese image, in the original five output coordinates. -/
theorem fiveTernary_rankThree_noLine (M : NormalForms k 3 5) (two : (2:k)≠0)
    (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6) (onto : Function.Surjective L) (ker : L.ker=k ∙ c)
    (values : ∀ x, L (sixTernarySquare x)=M.mapValue x) (rank : (sixTernarySymmetric c).rank=3)
    (y v : Vec k 5) (ny : y≠0)
    (line : ∀ s t : k, s • v+t • y∈MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k (Set.range M.mapValue))) :
    ∃ r : k, v=r • y := by
  obtain ⟨κ,S,T,full,model⟩ := fiveTernary_coordinates_of_centreRank M two L c onto ker values (by omega)
  rcases fiveTernary_nonsquareCentre_outputPencil M κ two S T model y v ny line with h|⟨zero,_⟩
  · exact h
  exact ((full.mpr rank) zero).elim

/-- The unique projective line of a rank-two projection is present in
the actual image. Every pencil in the closed image through a nonzero
output is proportional or lies on this same line. -/
theorem fiveTernary_rankTwo_uniqueLine (M : NormalForms k 3 5) (two : (2:k)≠0)
    (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6) (onto : Function.Surjective L) (ker : L.ker=k ∙ c)
    (values : ∀ x, L (sixTernarySquare x)=M.mapValue x) (rank : (sixTernarySymmetric c).rank=2) :
    ∃ W : Submodule k (Vec k 5), finrank k W=2 ∧ (W : Set _)⊆Set.range M.mapValue ∧
      ∀ (y v : Vec k 5), y≠0 →
        (∀ s t : k, s • v+t • y∈MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k (Set.range M.mapValue))) →
        (∃ r : k, v=r • y) ∨ (y∈W ∧ v∈W) := by
  obtain ⟨κ,S,T,full,model⟩ := fiveTernary_coordinates_of_centreRank M two L c onto ker values (by omega)
  have nk : κ=0 := by by_contra nz; have := full.mp nz; omega
  subst κ
  let D : Vec k 5 →ₗ[k] Vec k 3 := LinearMap.pi ![(LinearMap.proj 2).comp T.toLinearMap,
    (LinearMap.proj 3).comp T.toLinearMap,(LinearMap.proj 4).comp T.toLinearMap]
  have value (z : Vec k 5) : D z=![T z 2,T z 3,T z 4] := by funext i; fin_cases i <;> rfl
  have surj : Function.Surjective D := by
    intro z
    refine ⟨T.symm ![0,0,z 0,z 1,z 2],?_⟩
    rw [value,T.apply_symm_apply]
    funext i; fin_cases i <;> rfl
  have size := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_fin_fun,finrank_fin_fun] at size
  have identify (z : Vec k 5) : z∈D.ker ↔ T z 2=0 ∧ T z 3=0 ∧ T z 4=0 := by
    rw [LinearMap.mem_ker,value]
    exact ⟨fun eq ↦ ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩,
      fun ⟨a,b,c⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  refine ⟨D.ker,by omega,?_,?_⟩
  · intro z hz
    obtain ⟨a,b,c⟩ := (identify z).mp hz
    exact fiveTernary_rankTwoCentre_lineInImage M S T model z a b c
  · intro y v ny line
    rcases fiveTernary_nonsquareCentre_outputPencil M 0 two S T model y v ny line with prop|⟨_,a,b,c,d,e,h⟩
    · exact Or.inl prop
    exact Or.inr ⟨(identify y).mpr ⟨a,b,c⟩,(identify v).mpr ⟨d,e,h⟩⟩

end DimensionGrowth
