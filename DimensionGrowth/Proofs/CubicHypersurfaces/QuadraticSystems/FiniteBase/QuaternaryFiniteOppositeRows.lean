/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs

/-! Opposite scalars for a generically finite quaternary presentation over
the algebraic closure, for any residual cubic. The free plane may move
under Frobenius. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- The equal-gradient incidence costs at most two free blocks and one
exceptional fibre dimension, uniformly in the number of outputs. -/
theorem quaternaryFinite_hessianPairs_dimension {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {f : ℕ} {F : Poly k (f+4)} (M : NormalForms k 4 f) (model : M.hasModel F)
    (hom : F.IsHomogeneous 3) (base : M.base.Finite) (gen : M.genericallyFinite) :
    dimAtMost (hessianKernelPairs F) ((f+f+1:ℕ):ℤ) := by
  apply M.hessianPairs_dimension_of_gradientPairs model hom
  apply M.gradientPairs_dimension_of_outputPairs 1
  intro r
  obtain ⟨d,cap⟩ := M.outputRank_lt_constructible (r+1)
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤r}
  have cx : complexity S d := by
    convert cap using 1
    ext p
    exact Nat.lt_succ_iff.symm
  exact M.equalPairs_over S cx (M.finiteBase_jacobianRank_dimension gen base r)
    (fun x _ ↦ normalForms_finiteBase_fibers M base (M.mapValue x))

theorem quaternaryFinite_hessianCodim {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {f : ℕ} (lo : 4≤f) {F : Poly k (f+4)} (M : NormalForms k 4 f) (model : M.hasModel F)
    (hom : F.IsHomogeneous 3) (base : M.base.Finite) (gen : M.genericallyFinite) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k (f+4))) ∧ (hessian F h).rank=r} (7-r) := by
  let S := {h | h∉(⊥ : Submodule k (Vec k (f+4))) ∧ (hessian F h).rank=r}
  refine Or.inr ⟨by omega,?_⟩
  by_cases high : 7≤r
  · rw [Nat.sub_eq_zero_of_le high,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ _)
  have total := affineDim_le_of_dimAtMost (quaternaryFinite_hessianPairs_dimension M model hom base gen)
  rw [show f+f+1=(f-3)+(f+4) by omega] at total
  have dims := hessianRankLocus_of_pairs total r
  have sub : S⊆{h | (hessian F h).rank≤r} := fun _ h ↦ h.2.le
  rw [show f+4-(7-r)=(f-3)+r by omega]
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost dims)

theorem quaternaryFinite_oppositeTable_fifth (n : ℕ) (lo : 8≤n) :
    ∀ a∈oppositeRankTable n (fun r ↦ 7-r),6*a.1-a.2≤5*(n:ℝ)-16 := by
  rintro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨r,full,pos,le,par,rfl⟩
  · have h : (8:ℝ)≤n := by exact_mod_cast lo
    norm_num
    linarith
  · have ord : (7:ℝ)≤((7-r:ℕ):ℝ)+2*(r:ℝ) := by exact_mod_cast (show 7≤(7-r)+2*r by omega)
    cases full with
    | false =>
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.cast_add,Nat.cast_sub le]
      linarith
    | true =>
      obtain ⟨t,rt⟩ := par rfl
      have exc : (9:ℝ)≤((7-r:ℕ):ℝ)+2*(r:ℝ) := by exact_mod_cast (show 9≤(7-r)+2*r by omega)
      simp only [ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_sub le]
      linarith

/-- The full opposite contribution off the zero displacement. Its
support and its amplitude are measured on the original residue field. -/
theorem quaternaryFinite_oppositeFixedRows (gauss : Claim.quadraticAndScalarSums) (f : ℕ) (lo : 4≤f) :
    let n := f+4
    ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n)
      (ψ : AddChar k ℂ),F.IsHomogeneous 3 → geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite) →
      ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) (front z) (back z))
        (oppositeRankTable n (fun r ↦ 7-r)) d 2 := by
  intro n
  obtain ⟨d,_,estimate⟩ := oppositeCubic_rankRows gauss n (fun r ↦ 7-r) (fun r _ ↦ by dsimp [n];omega)
  refine ⟨d,?_⟩
  rintro k _ _ _ _ F ψ hom ⟨M,model,base,gen⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=Alg k) F).symm.trans (M.genericallyFinite_effective model gen geo)
  have origin (h : Vec k n) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) n)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),
      fun eq ↦ by ext; simp [eq,extendVec]⟩
  simpa only [origin] using estimate k F ψ ⊥ hom eff nt odd (quaternaryFinite_hessianCodim lo M model geo base gen)

end DimensionGrowth
