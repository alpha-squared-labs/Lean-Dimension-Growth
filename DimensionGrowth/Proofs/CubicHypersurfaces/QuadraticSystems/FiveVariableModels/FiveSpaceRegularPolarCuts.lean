/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext

/-! A fixed pencil of independent polar quadrics in a five-dimensional
space meets the polars of every four-dimensional subspace whose
polar rank is at most two everywhere. Four quadratic equations
suffice for all these subspaces. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem fiveSpace_regularPolarCuts {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (S : Submodule K (Vec K n)) (dim : finrank K S=5) (rank : 2≤directionalRank F S)
    (high : ∃ h∈S,3≤effective (polar F h)) :
    ∃ E : Finset (Poly K n),E.card≤4 ∧ (∀ q∈E,q.IsHomogeneous 2 ∧ q≠0) ∧
      ∀ W≤S,4≤finrank K W → (∀ h∈W,(hessian F h).rank≤2) →
        ∃ h∈W,∃ q∈E,∃ a : K,a≠0 ∧ polar F h=a • q := by
  let B := Fintype.linearCombination K fun i ↦ pderiv i F
  let f := B.comp S.subtype
  have size : 2≤finrank K f.range := by
    rw [show f=B.comp S.subtype from rfl,LinearMap.range_comp,S.range_subtype,←Submodule.span_eq S,Submodule.map_span]
    exact rank
  obtain ⟨h,hs,high⟩ := high
  let p : f.range := ⟨polar F h,⟨⟨h,hs⟩,rfl⟩⟩
  have np : p≠0 := by
    intro nil
    have z : polar F h=0 := congrArg Subtype.val nil
    rw [←quadricHessian_rank_effective (cubicPolar_homogeneous hom h),z,map_zero,Matrix.rank_zero] at high
    omega
  obtain ⟨q,ind⟩ := exists_linearIndependent_pair_of_one_lt_finrank size np
  obtain ⟨v,hv⟩ := q.property
  have image : LinearIndependent K ![B h,B v.val] := by
    have eq : f.range.subtype ∘ ![p,q]=![B h,B v.val] := by funext i;fin_cases i;exact rfl;exact hv.symm
    exact eq ▸ ind.map' f.range.subtype f.range.ker_subtype
  let cols : Fin 2 → Vec K n := ![h,v.val]
  have mapped : B ∘ cols=![B h,B v.val] := by funext i;fin_cases i <;> rfl
  let L := Fintype.linearCombination K cols
  have comp : B.comp L=Fintype.linearCombination K (B ∘ cols) := by ext a;simp [L,Fintype.linearCombination_apply]
  have inj : Function.Injective (B.comp L) := by rw [comp,mapped];exact image.fintypeLinearCombination_injective
  have ds : finrank K L.range=2 := (LinearEquiv.ofInjective L (fun x y e ↦ inj (congrArg B e))).finrank_eq.symm.trans (finrank_fin_fun K)
  have ls : L.range≤S := by
    rw [show L=Fintype.linearCombination K cols from rfl,Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩;fin_cases i;exact hs;exact v.property
  obtain ⟨E,card,proper,cover⟩ := polarPencil_minorQuadrics (polar F h) (polar F v.val) (cubicPolar_homogeneous hom h)
    (cubicPolar_homogeneous hom v.val) high
  refine ⟨E,card,proper,?_⟩
  intro W ws big low
  have dims := Submodule.finrank_sup_add_finrank_inf_eq L.range W
  have cap := Submodule.finrank_mono (sup_le ls ws)
  obtain ⟨z,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp
    (show 1≤finrank K (L.range ⊓ W : Submodule K _) by omega))
  obtain ⟨a,eq⟩ := mem.1
  have live : polar F z≠0 := by
    intro bad
    have nil := inj (show (B.comp L) a=(B.comp L) 0 by rw [map_zero];exact (congrArg B eq).trans bad)
    exact nz (eq.symm.trans (nil ▸ L.map_zero))
  have inPair : polar F z∈Submodule.span K ({polar F h,polar F v.val} : Set _) := by
    have range : Set.range (B ∘ cols)=({polar F h,polar F v.val} : Set _) := by rw [mapped];change Set.range ![polar F h,polar F v.val]=_;ext y;simp [or_comm]
    rw [←range,←Fintype.range_linearCombination,←comp]
    exact ⟨a,congrArg B eq⟩
  have bound := low z mem.2
  rw [←cubicHessianMap_apply hom] at bound
  change (quadricHessian K n (polar F z)).rank≤2 at bound
  rw [quadricHessian_rank_effective (cubicPolar_homogeneous hom z)] at bound
  exact ⟨z,mem.2,(cover _ inPair live).resolve_left (by omega)⟩

end DimensionGrowth
