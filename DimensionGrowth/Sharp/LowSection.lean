/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePencilTrace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRadicalWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LowPolarSingularSpaceCount
public import DimensionGrowth.Sharp.NullClusters
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Tactic

/-! Exact endpoint. Adapted from LowPolarSingularSpaceCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


variable {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}

theorem rankOneSection (hom : F.IsHomogeneous 3) (P : Submodule K (Vec K n))
    (proper : P ≠ ⊤) (sing : (P:Set _) ⊆ singularCone F)
    (low : ∀ h ∈ P, (hessian F h).rank ≤ 1) : ∃ H, invariantSection F H P := by
  have sufficient (H : Submodule K (Vec K n)) (cod : finrank K H + 1 = n) (sub : P ≤ H)
      (van : ∀ h ∈ P, ∀ w ∈ H, w ⬝ᵥ hessian F h *ᵥ w = 0) : ∃ H, invariantSection F H P := by
    refine ⟨H,cod,sub,fun x hx h hh ↦ (sectionVertex_invariant F H cod).2.2 x hx h ⟨sub hh,?_⟩⟩
    intro w hw
    have diag := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.2 w
    rw [show quadricHessian K n (polar F h)=hessian F h from cubicHessianMap_apply hom h] at diag
    exact (mul_eq_zero.mp (diag.symm.trans (van h hh w hw))).resolve_left (two_ne_zero : (2:K)≠0)
  by_cases high : ∃ h ∈ P, 1 ≤ (hessian F h).rank
  · obtain ⟨h,hh,rk⟩ := high
    let H := (hessian F h).mulVecLin.ker
    have cod := (hessian F h).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at cod
    have dim : finrank K H + 1 = n := by dsimp [H]; have := low h hh; omega
    apply sufficient H dim (fun _ hv ↦ pairZero hom sing hh hv)
    intro v hv w hw
    apply symmetricPencil_kernelPair _ _ (hessian_isSymm F h) _ hw hw
    intro t
    have eq : hessian F (h+t • v)=hessian F h+t • hessian F v := by
      simp only [←cubicHessianMap_apply hom,map_add,map_smul]
    exact eq ▸ (low _ (P.add_mem hh (P.smul_mem t hv))).trans rk
  obtain ⟨a,na,sub⟩ := P.exists_le_ker_of_lt_top proper.lt_top
  apply sufficient a.ker ((Module.Dual.finrank_ker_add_one_of_ne_zero na).trans (finrank_fin_fun K)) sub
  intro h hh w _
  have dim : (hessian F h).rank = 0 := Nat.eq_zero_of_not_pos (fun pos ↦ high ⟨h,hh,pos⟩)
  rw [←Matrix.finrank_range_mulVecLin] at dim
  have nil := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dim)
  have z : hessian F h *ᵥ w = 0 := by change (hessian F h).mulVecLin w = 0; rw [nil]; rfl
  rw [z,dotProduct_zero]

theorem centreVanish [NumberField K] {D : Submodule K (Vec K n)} {R B : ℝ}
    (hom : F.IsHomogeneous 3) (sing : (D:Set _) ⊆ singularCone F)
    {S : Set (Vec K n)} (box : S ⊆ zeroBox F B) {p : Vec K n} (hp : p ∈ S) :
    ∀ h ∈ space D S R p, eval p (polar F h)=0 := by
  let ev := (aeval (R:=K) p).toLinearMap.comp (Fintype.linearCombination K fun i ↦ pderiv i F)
  have on : space D S R p ≤ ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,mem,rfl⟩
    exact smallRadical_actualPolar hom (box mem.1.1).2 (box hp).2 (sing mem.1.2.1)
  exact fun _ hh ↦ on hh

end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpKernel

def Claim.sharpLowSection : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    {D : Submodule K (Vec K n)} {R B : ℝ} {S : Set (Vec K n)} {p : Vec K n},
    F.IsHomogeneous 3 → D ≠ ⊤ → (D:Set _) ⊆ singularCone F → S ⊆ zeroBox F B → p ∈ S →
    ¬ regularAt F D S R p → ¬ nullAt F D S R p → ∃ H, invariantSection F H (space D S R p)

theorem Result.sharpLowSection : Claim.sharpLowSection := by
  intro K _ _ n F D R B S p hom proper sing box hp low live
  let P := space D S R p
  have sub : P ≤ D := spaceSub D S R p
  have incl : (P:Set _) ⊆ singularCone F := fun _ h ↦ sing (sub h)
  by_cases two : ∃ h ∈ P, 2 ≤ (hessian F h).rank
  · have active : ∃ h ∈ P, hessian F p *ᵥ h ≠ 0 := by
      by_contra! dead
      exact live ⟨two,dead⟩
    exact singularLowPolar_markedSection hom P incl p (centreVanish hom sing box hp) active
      (fun h hh ↦ le_of_not_gt (fun high ↦ low ⟨h,hh,high⟩))
  exact rankOneSection hom P (ne_top_of_le_ne_top proper sub) incl
    (fun h hh ↦ le_of_not_gt (fun high ↦ two ⟨h,hh,high⟩))

end DimensionGrowth
