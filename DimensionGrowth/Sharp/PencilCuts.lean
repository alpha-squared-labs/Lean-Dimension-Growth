/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPolarCuts
public import DimensionGrowth.Sharp.LowSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FiveSpaceRegularPolarCuts. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel

theorem polarCuts {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (S : Submodule K (Vec K n)) (rank : 2≤directionalRank F S)
    (high : ∃ h∈S,3≤effective (polar F h)) :
    ∃ E : Finset (Poly K n),E.card≤4 ∧ (∀ q∈E,q.IsHomogeneous 2 ∧ q≠0) ∧
      ∀ W≤S,finrank K S ≤ finrank K W + 1 → (∀ h∈W,(hessian F h).rank≤2) →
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


theorem kernelIff {K : Type} [Field K] {n : ℕ} {F : Poly K n} {h : Vec K n} :
    h ∈ kernelSpace F ↔ polar F h=0 := by
  rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
  rfl

theorem kernelDim {K : Type} [Field K] {F : Poly K 10} (eff : effective F=8) :
    finrank K (kernelSpace F) = 2 := by
  rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
  have rank := (vertex_kernel_rank F).2
  change effective F + finrank K (Fintype.linearCombination K (fun i ↦ pderiv i F)).ker = 10 at rank
  rw [eff] at rank
  exact Nat.add_left_cancel (show 8 + _ = 8 + 2 from rank)

end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpKernel

def Claim.sharpPencilCuts : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {F : Poly K 10} (D : Submodule K (Vec K 10)),
    F.IsHomogeneous 3 → effective F=8 → 4 ≤ finrank K D → kernelSpace F ≤ D →
    (D:Set _) ⊆ singularCone F → (∃ h ∈ D,3 ≤ (hessian F h).rank) →
    ∃ E : Finset (Poly K 10), E.card ≤ 4 ∧ (∀ q ∈ E,q.IsHomogeneous 2 ∧ q ≠ 0) ∧
      ∀ {S : Set (Vec K 10)} {B R : ℝ} {p : Vec K 10}, S ⊆ zeroBox F B → p ∈ S →
      (∀ q ∈ E, eval p q ≠ 0) → ¬regularAt F D S R p →
      finrank K (space D S R p ⊔ kernelSpace F : Submodule K _) + 2 ≤ finrank K D

theorem Result.sharpPencilCuts : Claim.sharpPencilCuts := by
  intro K _ _ F D hom eff lo inside sing high
  have rank : 2 ≤ directionalRank F D := by
    have rk := smallRadical_polarRank F D inside
    rw [kernelDim eff] at rk
    omega
  obtain ⟨v,hv,hit⟩ := high
  have large : 3 ≤ effective (polar F v) := by
    rw [←quadricHessian_rank_effective (cubicPolar_homogeneous hom v),
      show quadricHessian K 10 (polar F v)=hessian F v from cubicHessianMap_apply hom v]
    exact hit
  obtain ⟨E,card,proper,cut⟩ := polarCuts hom D rank ⟨v,hv,large⟩
  refine ⟨E,card,proper,?_⟩
  intro S B R p box hp outside low
  let P := space D S R p
  let W := P ⊔ kernelSpace F
  have sub : W ≤ D := sup_le (spaceSub D S R p) inside
  let ev := (aeval (R:=K) p).toLinearMap.comp (Fintype.linearCombination K fun i ↦ pderiv i F)
  have on : W ≤ ev.ker := by
    refine sup_le (fun _ h ↦ centreVanish hom sing box hp _ h) ?_
    intro h hh
    change eval p (polar F h)=0
    rw [kernelIff.mp hh,map_zero]
  have lr (h) (mem : h ∈ W) : (hessian F h).rank ≤ 2 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp mem
    have zero : hessian F v = 0 := by
      rw [←cubicHessianMap_apply hom]
      change quadricHessian K 10 (polar F v) = 0
      rw [kernelIff.mp hv,map_zero]
    have eq : hessian F (u+v)=hessian F u := by
      rw [←cubicHessianMap_apply hom,map_add,cubicHessianMap_apply hom,cubicHessianMap_apply hom,zero,add_zero]
    rw [eq]
    exact le_of_not_gt (fun gt ↦ low ⟨u,hu,gt⟩)
  change finrank K W + 2 ≤ finrank K D
  by_contra! lt
  obtain ⟨h,hh,q,hq,b,nb,eq⟩ := cut W sub (by omega) lr
  have z : eval p (polar F h)=0 := on hh
  rw [eq,smul_eq_C_mul,map_mul,eval_C] at z
  exact outside q hq ((mul_eq_zero.mp z).resolve_left nb)

end DimensionGrowth
