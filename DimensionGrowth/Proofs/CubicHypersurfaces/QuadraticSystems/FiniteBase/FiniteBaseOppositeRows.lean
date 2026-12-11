/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The opposite-scalar part of the ten-variable finite-base system.
The displacement-rank filtration and the proper dual quadric at positive
even rank yield the required bounds on the original twenty parameters. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The locus of displacements of polar rank r costs at least
7-r conditions, including those lying in the free six-space. -/
theorem finiteBaseSix_hessianCodim {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {F : Poly k 10} (M : NormalForms k 4 6) (model : M.hasModel F)
    (base : M.base.Finite) (gen : M.genericallyFinite) (hom : F.IsHomogeneous 3) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r} (7-r) := by
  let S := {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r}
  refine Or.inr ⟨by omega,?_⟩
  by_cases high : 7≤r
  · rw [Nat.sub_eq_zero_of_le high,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ _)
  have kernel := M.finiteBase_hessianPairs_dimension model hom gen base
  have dims := hessianRankLocus_of_pairs (e:=3) (affineDim_le_of_dimAtMost kernel) r
  have sub : S ⊆ {h | (hessian F h).rank≤r} := fun _ hz ↦ hz.2.le
  rw [show 10-(7-r)=3+r by omega]
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost dims)

theorem finiteBaseSixOpposite_fifth : ∀ a∈oppositeRankTable 10 (fun m ↦ 7-m), 6*a.1-a.2≤34 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨m,f,pos,le,par,rfl⟩
  · norm_num
  · interval_cases m <;> cases f <;> norm_num
    norm_num at par

/-- The unmasked opposite-scalar contribution on nonzero displacements.
The constants are uniform in the field, the geometric presentation, all
six quadrics, and the residual cubic. -/
theorem finiteBaseSix_oppositeFixedRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ b : ℕ, (oppositeRankTable 10 (fun m ↦ 7-m)).length≤b ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 6 (fun M ↦ M.base.Finite ∧ M.genericallyFinite) → ψ≠1 → ringChar k≠2 →
      rows (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) (oppositeRankTable 10 (fun m ↦ 7-m)) b 2 := by
  obtain ⟨b,length,use⟩ := oppositeCubic_rankRows gauss 10 (fun r ↦ 7-r) (fun r _ ↦ by omega)
  refine ⟨b,length,?_⟩
  intro k _ _ _ _ F ψ hom ⟨M,model,base,gen⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=Alg k) F).symm.trans (M.genericallyFinite_effective model gen geo)
  have origin (h : Vec k 10) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) 10)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),
      fun eq ↦ by ext; simp [eq,extendVec]⟩
  simpa only [origin] using use k F ψ ⊥ hom eff nt odd (finiteBaseSix_hessianCodim M model base gen geo)

theorem finiteBaseSix_oppositeRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 6 (fun M ↦ M.base.Finite ∧ M.genericallyFinite) → ψ≠1 → ringChar k≠2 →
      fitsFifth (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  obtain ⟨b,len,use⟩ := finiteBaseSix_oppositeFixedRows gauss
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom model nt odd
  refine ⟨_,len,?_,use k F ψ hom model nt odd⟩
  simpa only [Nat.cast_ofNat,show 5*(10:ℝ)-16=34 by norm_num] using finiteBaseSixOpposite_fifth

end DimensionGrowth
