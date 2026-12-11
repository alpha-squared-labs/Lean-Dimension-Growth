/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeUncontractedLevels
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! A common linear factor of a pencil in the active net cuts out an
original hyperplane on which two independent geometric radical polars vanish. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def uncontractedRadicalPolars {K : Type} [Field K] {n : ℕ} (F : Poly K n) (A S : Submodule K (Vec K n)) : Prop :=
  ∀ (H D : Submodule K (Vec K n)),finrank K H+1=n → S≤H → D≤A →
    (∀ a∈D,∀ x∈H,eval x (polar F a)=0) → finrank K D≤1

theorem quadricRadical_uncontractedFrame {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)] {N R : ℕ}
    {F : Poly k (N+3)} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k (N+3))}
    {A : Submodule (Alg k) (Vec (Alg k) (N+3))} (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) R)
    (unc : uncontractedRadicalPolars (geometric F) A (baseSpace U))
    (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (span : ∀ v,v∈U ↔ (E v).2=0)
    (pair : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t)
    (radical : ∀ a,M*ᵥa=0 → ∀ v∈U,hessian F (E.symm (a,0))*ᵥv=0) :
    noContractedRadicalLine (quadricRadicalOutputMap M B).range := by
  let f := quadricRadicalOutputMap M B
  let J := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 3))
  let I := J.comp M.mulVecLin.ker.subtype
  have iapply (c : M.mulVecLin.ker) : I c=E.symm (c.val,0) := rfl
  have inj : Function.Injective I := fun c d h ↦ Subtype.ext (congrArg Prod.fst (E.symm.injective h))
  intro W sub two L lin nl
  by_contra! div
  obtain ⟨a,rfl⟩ := homogeneous_one lin
  have na : a≠0 := by rintro rfl;apply nl;simp [linForm]
  let g := dotProductEquiv k (Fin 3) a
  let P := g.comp ((LinearMap.snd k (Vec k N) (Vec k 3)).comp E.toLinearMap)
  have np : P≠0 := by
    intro eq
    apply (dotProductEquiv k _).map_ne_zero_iff.mpr na
    apply LinearMap.ext
    intro t
    have z := DFunLike.congr_fun eq (E.symm (0,t))
    simpa [P,g] using z
  let T := W.comap f
  let D := T.map I
  have ud : D≤U := by
    rintro _ ⟨b,_,rfl⟩
    exact (span _).mpr (by simp [iapply])
  have uh : U≤P.ker := by
    intro c hc
    change g (E c).2=0
    rw [(span c).mp hc,map_zero]
  have radicalSub : baseSpace D≤A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact groundHessian_mem_radical hom flag (ud ⟨b,hb,rfl⟩) (radical b.val b.property)
  have van (c : Vec k (N+3)) (hc : c∈D) (y : Vec k (N+3)) (hy : y∈P.ker) : eval y (polar F c)=0 := by
    obtain ⟨b,hb,rfl⟩ := hc
    let t := (E y).2
    let p := E.symm (0,t)
    let s := E.symm ((E y).1,0)
    have decomp : p+s=y := by rw [←map_add];simp [t]
    have hs : s∈U := (span s).mpr (by simp [s])
    have shift : eval y (polar F (I b))=eval p (polar F (I b)) := by
      have kill := radical b.val b.property s hs
      rw [←iapply] at kill
      have value (x : Vec k (N+3)) : x ⬝ᵥ hessian F (I b) *ᵥ x=2*eval x (polar F (I b)) := by
        rw [←cubicHessianMap_apply hom]
        exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 x
      apply mul_left_cancel₀ (NeZero.ne (2:k))
      rw [←value,←value,←decomp,mulVec_add,kill,add_zero,add_dotProduct,
        (hessian_isSymm F (I b)).dotProduct_mulVec_comm (x:=s),kill,dotProduct_zero,add_zero]
    have zero : eval t (linForm a)=0 := by
      change g t=0 at hy
      simpa [linForm,dotProduct,g] using hy
    obtain ⟨Q,eq⟩ := div (f b) hb
    rw [shift,iapply,show p=E.symm (0,t) from rfl,pair,←quadricRadicalOutput_eval M B b,
      show quadricRadicalOutputMap M B b=f b from rfl,eq,map_mul,zero,zero_mul]
  have dimP := Module.Dual.finrank_ker_add_one_of_ne_zero np
  rw [Module.finrank_fin_fun] at dimP
  have small := unc (baseSpace P.ker) (baseSpace D) (by rwa [baseSpace_finrank])
    (Submodule.span_mono (Set.image_mono uh)) radicalSub (fun c hc y hy ↦ by
      by_contra nz
      obtain ⟨b,hb,x,hx,live⟩ := normalFlag_positive_ground hom (ud.trans uh) ⟨c,hc,y,hy,nz⟩
      exact live (van b hb x hx))
  rw [baseSpace_finrank,show finrank k D=finrank k T from (Submodule.equivMapOfInjective I inj T).finrank_eq.symm] at small
  have le := Submodule.finrank_map_le f (p:=T)
  rw [show T.map f=W from Submodule.map_comap_eq_self sub] at le
  omega

end DimensionGrowth
