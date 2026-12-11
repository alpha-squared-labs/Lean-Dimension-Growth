/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Opposite scalars on the effective six-ternary model. Hessian kernel
pairs cost dimension twelve; this supplies the full displacement-rank
budget, including the even-rank zero level of the dual quadratic. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

theorem sixTernary_hessianCodim {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {F : Poly k 9} (M : NormalForms k 3 6) (model : M.hasModel F) (free : M.base=∅) (hom : F.IsHomogeneous 3)
    (m : ℕ) : codimAtLeast {h | h∉(⊥ : Submodule k (Vec k 9)) ∧ (hessian F h).rank=m} (6-m) := by
  let S := {h | h∉(⊥ : Submodule k (Vec k 9)) ∧ (hessian F h).rank=m}
  refine Or.inr ⟨by omega,?_⟩
  by_cases high : 6≤m
  · rw [Nat.sub_eq_zero_of_le high,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ _)
  have kernel := M.baseFree_hessianPairs_dimension model free hom
  have dims := hessianRankLocus_of_pairs (e:=3) (affineDim_le_of_dimAtMost kernel) m
  have sub : S⊆{h | (hessian F h).rank≤m} := fun h hz ↦ hz.2.le
  rw [show 9-(6-m)=3+m by omega]
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost dims)

theorem sixTernaryOpposite_quarter : ∀ a∈oppositeRankTable 9 (fun m ↦ 6-m), 5*a.1-a.2≤23 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨m,f,pos,le,par,rfl⟩
  · norm_num
  · interval_cases m <;> cases f <;> norm_num
    norm_num at par

/-- The row space costs nine minus the polar rank, and the full even
sum costs one more equation on that row space. -/
theorem sixTernary_oppositeRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 9) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → geomNormal F 3 6 (fun M ↦ M.base=∅) →
      ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (9+9) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) (oppositeRankTable 9 (fun m ↦ 6-m)) b 2 := by
  obtain ⟨b,_,use⟩ := oppositeCubic_rankRows gauss 9 (fun m ↦ 6-m) (fun m _ ↦ by omega)
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom ⟨M,model,free⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=Alg k) F).symm.trans (M.baseFree_effective model free geo)
  have base (h : Vec k 9) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) 9)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext; simp [eq,extendVec]⟩
  simpa only [base] using use k F ψ ⊥ hom eff nt odd (sixTernary_hessianCodim M model free geo)

end DimensionGrowth
